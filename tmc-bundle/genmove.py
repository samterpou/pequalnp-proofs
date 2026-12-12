"""Generate a TMC straight-line move program + run proof (Fin 6 stacks, Bool).

Stack model: list of segments ('P', X) = pairs X, ('F',) = false, ('R', x) = raw list x.
Steps: ('f', k)      push false onto k (one block)
       ('mp', a, b)  movePairs a [b]   (a must start with P X, F)
       ('mt', a, b)  moveTo a [b]      (a must be a single raw segment)
usage: python genmove.py   (edit OPS at bottom) -> prints Lean
"""
import sys


def rev(x):
    return x[:-len('.reverse')] if x.endswith('.reverse') else x + '.reverse'


def render(segs):
    if not segs:
        return '[]'
    s = segs[0]
    rest = segs[1:]
    if s[0] == 'F':
        if not rest:
            return '[false]'
        return 'false :: ' + wrap(render(rest))
    if s[0] == 'P':
        if not rest:
            return f'pairs {s[1]}'
        return f'pairs {s[1]} ++ ' + wrap(render(rest))
    if s[0] == 'R':
        if not rest:
            return s[1]
        return f'{s[1]} ++ ' + wrap(render(rest))


def wrap(t):
    return t if (' ' not in t or t.startswith('[')) else f'({t})'


def mk(st):
    return 'mk ' + ' '.join(wrap(render(s)) if render(s) != '[]' else '[]' for s in st)


def gen(name, args, init, steps, final_note=''):
    st = [list(s) for s in init]
    prog = []
    lines = []
    costs = []
    i = 0
    # merge consecutive pushes into one block
    j = 0
    blocks = []
    while j < len(steps):
        if steps[j][0] == 'f':
            ks = []
            while j < len(steps) and steps[j][0] == 'f':
                ks.append(steps[j][1]); j += 1
            blocks.append(('f', ks))
        else:
            blocks.append(steps[j]); j += 1
    for b in blocks:
        i += 1
        before = mk(st)
        if b[0] == 'f':
            body = '.done'
            for k in reversed(b[1]):
                body = f'(TMC.B.pushC {k} false {body})'
            body = body[1:-1] if body.startswith('(') else body
            prog.append(f'(.blk ({body} : BB 6))')
            for k in b[1]:
                st[k] = [('F',)] + st[k]
            after = mk(st)
            lines.append(f'  have h{i} := Run.blk ({body} : BB 6) (none, {before})')
            lines.append(f'  have e{i} : Blk.run ({body} : BB 6) (none, {before}) = (none, {after}) := by')
            lines.append(f'    simp only [TMC.B.pushC, Blk.run]; congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]')
            lines.append(f'  rw [e{i}] at h{i}')
            costs.append('1')
        elif b[0] == 'mp':
            a, ds = b[1], b[2]
            if isinstance(ds, int):
                ds = [ds]
            sa = st[a]
            assert sa[0][0] == 'P' and sa[1][0] == 'F', (b, sa)
            X = sa[0][1]
            rest = sa[2:]
            dl = ', '.join(str(d) for d in ds)
            prog.append(f'(movePairs {a} [{dl}])')
            st[a] = rest
            for d in ds:
                st[d] = [('P', rev(X))] + st[d]
            after = mk(st)
            dlt = ', '.join(f'({d} : Fin 6)' for d in ds)
            lines.append(f'  have h{i} := movePairs_run ({a} : Fin 6) [{dl}] (by simp) (by simp) {X} {wrap(render(rest))} none ({before}) (by simp [mk])')
            lines.append(f'  have e{i} : (fun k => if k = ({a} : Fin 6) then {wrap(render(rest))} else if k ∈ [{dlt}] then pairs {X}.reverse ++ ({before}) k else ({before}) k) = {after} := by')
            lines.append(f'    funext k; fin_cases k <;> simp [mk]')
            lines.append(f'  rw [e{i}] at h{i}')
            costs.append(f'2 * {X}.length + 3')
        elif b[0] == 'mt':
            a, d = b[1], b[2]
            sa = st[a]
            assert len(sa) == 1 and sa[0][0] == 'R', (b, sa)
            x = sa[0][1]
            prog.append(f'(moveTo {a} [{d}])')
            st[a] = []
            st[d] = [('R', rev(x))] + st[d]
            after = mk(st)
            lines.append(f'  have h{i} := moveTo_run ({a} : Fin 6) [{d}] (by simp) (by simp) none ({before})')
            lines.append(f'  have e{i} : moveToS ({a} : Fin 6) [{d}] ({before}) = {after} := by')
            lines.append(f'    funext k; fin_cases k <;> simp [moveToS, mk]')
            lines.append(f'  rw [e{i}] at h{i}')
            costs.append(f'2 * {x}.length + 2')
    n = i
    p = prog[-1]
    for q in reversed(prog[:-1]):
        p = f'(.seq {q} {p})'
    chain = f'h{n}'
    for k in range(n - 1, 0, -1):
        chain = f'(Run.seq h{k} {chain})'
    out = []
    out.append(f'def {name}P : BP 6 :=\n  {p}\n')
    out.append(f'theorem {name}P_run ({args} : List Bool) :\n    ∃ t, t ≤ BOUND ∧\n    Run {name}P (none, {mk([list(s) for s in init])})\n      (none, {mk(st)}) t := by')
    out += lines
    out.append(f'  refine ⟨_, ?_, {chain}⟩')
    out.append('  simp [mk]\n  omega\n')
    return '\n'.join(out), mk(st)


if __name__ == '__main__':
    which = sys.argv[1]
    E = []
    if which == 'rot':
        init = [[('P', 'A'), ('F',), ('P', 'B'), ('F',), ('P', 'C'), ('F',), ('R', 'r')], [], [], [], [], []]
        steps = [('f', 2), ('f', 3), ('f', 4), ('mp', 0, 2), ('mp', 0, 3), ('mp', 0, 4), ('mt', 0, 5), ('mt', 5, 1),
                 ('f', 1), ('mp', 2, 1), ('f', 1), ('mp', 4, 1), ('f', 1), ('mp', 3, 1)]
        txt, fin = gen('rot', 'A B C r', init, steps)
        print(txt.replace('BOUND', '4 * A.length + 4 * B.length + 4 * C.length + 4 * r.length + 30'))
    elif which == 'over':
        init = [[('P', 'A'), ('F',), ('P', 'B'), ('F',), ('R', 'r')], [], [], [], [], []]
        # (a, b, r) -> (b, a, b, r): copy B twice via two stacks
        steps = [('f', 2), ('mp', 0, 2), ('f', 3), ('f', 4), ('mp', 0, [3, 4]), ('mt', 0, 5), ('mt', 5, 1),
                 ('f', 1), ('mp', 4, 1), ('f', 1), ('mp', 2, 1), ('f', 1), ('mp', 3, 1)]
        txt, fin = gen('over', 'A B r', init, steps)
        print(txt.replace('BOUND', '4 * A.length + 6 * B.length + 4 * r.length + 30'))
