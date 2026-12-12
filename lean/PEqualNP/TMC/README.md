# TMC: verified polynomial-time machines from structured programs

TMC compiles small structured programs (blocks, sequencing, if, while) to Mathlib `FinTM2`
machines with **exact step counts**, so a polynomial-time claim
`PEqualNP.Library.ComputableInPolyTime ea eb f` reduces to a proof about the program, not the machine.
Everything checks with only `propext`, `Classical.choice`, `Quot.sound` (no `sorry`, no `native_decide`).

## Ready-to-use results (numbers in the hub encoding `PEqualNP.CircuitLowerBounds.encodeNat`)

Plain binary operations, input `encodeNat a ++ encodeNat b`:

| theorem | computes |
|---|---|
| `TMC.Add.add_polyTime` | `a + b` |
| `TMC.Sub.sub_polyTime` | `a - b` (truncated) |
| `TMC.Mul.mul_polyTime` | `a * b` (quadratic time) |
| `TMC.Cmp.le_polyTime`, `lt_polyTime`, `eq_polyTime` | `decide (a ≤ b)` etc. (`encodeBool`) |
| `TMC.MaxMin.max_polyTime`, `min_polyTime` | `max`, `min` |
| `TMC.NatOps.succ_polyTime` | `a + 1` (unary input `encodeNat a`) |

**Stack calculator** (each acts on the top of `encodeNat a ++ encodeNat b ++ rest` and passes `rest` through):
`TMC.Calc.addR_polyTime`, `TMC.Calc.subR_polyTime`, `TMC.Mul.mulR_polyTime`,
`TMC.Stack.dupR_polyTime`, `swapR_polyTime`, `dropR_polyTime`, `pushR_polyTime k`.

Chain them with `TMC.Pipeline.comp` (wraps `PEqualNP.Library.Machines.comp_polyTime`) and
`TMC.Pipeline.retype` (same machine, new typed view). Example, `(a, b) ↦ a² + b`:

```lean
theorem demo2 : ComputableInPolyTime E3 E2 (fun p => (p.1 * p.1 + p.2.1, p.2.2)) :=
  comp (comp dup3 mul4) TMC.Calc.addR_polyTime
```

## Generic transducer frameworks (prove a new operation in a few lines)

* `TMC.ZipNat.zip_polyTime`: any lockstep two-number transducer with one state bit.
* `TMC.ZipN.zipN_polyTime` / `TMC.Calc.zipNR_polyTime`: one result bit per position, then clear or strip
  high zeros; output is canonical `encodeNat`. You only prove `f p = if … then 0 else val (resN …)`.
* `TMC.ZipSel.zipSel_polyTime`: two result streams, keep one by the final state (max/min style).

## Writing your own machine

`Core.lean` (programs, `Run` semantics, simulation theorem `run_code`), `Wrap.lean`
(`computableInPolyTime`: from `∀ a, ∃ t, t+1 ≤ P(|ea a|) ∧ Run p init final t`), `Lib.lean`
(`moveTo`, `moveWhile`, `movePairs`, `copyNat` with run lemmas). `MulPass.lean` shows the most
composable lemma style: hypotheses only on the stacks read, result as `Function.update S …`.

## Standalone

`tmc-bundle/TMCBundle.lean` is all of the above in one file importing only `Mathlib` and
`PEqualNP.Defs.Base` (about 4150 lines, about 35 s to check). Copy what you need into a hand-in.
