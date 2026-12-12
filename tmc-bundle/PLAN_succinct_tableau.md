# Plan: row 4c13797fdedc (succinct 3-SAT tableau, piece 2)

Statement: work/v2/tmc/target_stmt.txt. Given an oblivious machine (δ finite; head functions P, Q
polytime in format EU = unary j, unary n, Nat.bits t → Nat.bits; "last write" property of Q) whose
runs of length T = 2^n (n+1)^c + c characterize L with witness w of length 2^n, produce
c₀, a, idx, chk with: index length N = n + c₀ (log₂(n+2) + 1), tab of length 2^N, and
x ∈ L ↔ ∃ tab, ∀ i (|i| = N), chk (x, [tab[ν (idx l (x,i))] | l < a] ++ i).

## Tableau layout
* Cells [0, 2^n): witness w.
* Step block t ∈ [0, T]: at base 2^n + t·B, B = Bs + k·Bw bits, Bs = bits for q+2 states,
  Bw = bits for g+3 symbols. Values decoded totally: dec_m(v) = v % m (avoids range rejection).
* Need 2^n + (T+1)·B ≤ 2^N: holds for c₀ ≥ c + log B + 2 (2^{c₀(log(n+2)+1)} ≥ (n+2)^{c₀}).

## Reads (a = 2Bs + k·Bw + k·Bw + 1 cells), for t = ν i
1. st(t) bits, st(t+1) bits.
2. wr(j, t) bits, all j.
3. wr(j, Q(j,n,t) − 1) bits, all j (dummy address when Q = 0).
4. witness cell P(0,n,t) − n (dummy when not in [n, n + 2^n)).
idx l (x, i) = padTo i (Nat.bits addr_l(n, t)), addr via calculator + fan over P, Q machines.
Fits because addr < 2^N (lemma `nu_padTo_bits`).

## chk(x, reads ++ i)
t = ν i. If t > T: true. If t = T: st(T) decodes to 1. If t < T: (t = 0 → st(0) decodes to 0) and
decode reads, compute read symbols per the statement's case split (Q = 0: input/witness;
else wr), compute o = δ(...), compare st(t+1), wr(·,t) with o.

## Proof directions
* (→) x ∈ L gives w, st, wr; tab := layout encoding; chk passes for every i.
* (←) define w, st, wr by decoding tab; chk at every t ≤ T gives the run equations; hypothesis
  gives x ∈ L. (The Q-property hypothesis is NOT needed by this direction if reads are taken
  directly from wr(j, Q−1); it is part of the given data.)

## Toolkit status (branch tmc-toolkit)
DONE: arithmetic, calculator, EU bridge (ofCalc), Nat.bits↔encodeNat, encodePair→Bool (pairIn),
padTo (pad_polyTime), typed fan-out (Fan.fan) for black-box P, Q.
TODO (in order):
1. `lenU`: encodePair (x, i) ↦ EU (j, |x|, ν i) for constant j (map x to trues; strip trailing
   falses of i).
2. `pow2`: unary n ↦ encodeNat 2^n (shift); T and base addresses via calculator.
3. Finite-table machine `tree K f`: decision-tree block (Blk.branch) of depth K, any
   f : List Bool → Bool on a K-prefix; generic proof by induction on K. Gives δ-lookup and decoding.
4. Bool combinators on encodeBool tuples (and, ite) via fan + pairIn.
5. Assemble idx_l, chk; prove the two directions (pure math, no machines).
