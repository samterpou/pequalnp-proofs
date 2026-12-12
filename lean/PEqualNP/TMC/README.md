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
`TMC.Stack.dupR_polyTime`, `swapR_polyTime`, `dropR_polyTime`, `pushR_polyTime k`,
`rotR_polyTime` (`(a,b,c,r) ↦ (b,c,a,r)`), `overR_polyTime` (`(a,b,r) ↦ (b,a,b,r)`).

Chain them with `TMC.Pipeline.comp` (wraps `PEqualNP.Library.Machines.comp_polyTime`) and
`TMC.Pipeline.retype` (same machine, new typed view). Example, `(a, b) ↦ a² + b`:

```lean
theorem demo2 : ComputableInPolyTime E3 E2 (fun p => (p.1 * p.1 + p.2.1, p.2.2)) :=
  comp (comp dup3 mul4) TMC.Calc.addR_polyTime
```

## Encoding bridges (`Bridge.lean`, `Conv.lean`)

* `TMC.Bridge.bitsOut_polyTime : ComputableInPolyTime encodeNat Nat.bits id`
* `TMC.Bridge.bitsIn_polyTime  : ComputableInPolyTime Nat.bits encodeNat id`
* `TMC.Bridge.eIn_polyTime`: `true^a false true^b false (Nat.bits c)` ↦ `encodeNat a ++ encodeNat b ++ encodeNat c`
  (unary counting by in-place binary increment).
* `TMC.Bridge.ofCalc`: any calculator program for `f (a, b, c)` gives
  `ComputableInPolyTime (fun p => List.replicate p.1 true ++ false :: List.replicate p.2.1 true ++ false :: Nat.bits p.2.2) Nat.bits f`,
  the exact input/output format of the head-position functions `P`, `Q` in the succinct-tableau rows.
  Example `TMC.Bridge.demoE`: `(n, j, t) ↦ n * t + j` is five lines.
* `TMC.Bridge.pairIn_polyTime : ComputableInPolyTime encodePair id (fun p => pairs p.1 ++ false :: p.2)`:
  takes `encodePair` (Bool ⊕ Bool) inputs, such as those of `idx`/`chk`, into a self-delimiting Bool string for TMC machines.
* `TMC.Pad.pad_polyTime : ComputableInPolyTime encodePair id (fun p => padTo p.2 p.1)`, where
  `padTo I A = (A ++ falses).take I.length` (exact length `I.length`), with `nu_padTo_bits`:
  the rows' little-endian `ν` of `padTo I (Nat.bits m)` is `m` when it fits. This is the output form `idx` needs.
* Generic loop lemmas in `Conv.lean` (any number of stacks): raw bits ↔ pairs, in-place increment, unary counting.

`tmc-bundle/genmove.py` generates program + proof for straight-line stack shuffles (how `rot`/`over` were made).

## Typed fan-out (`Fan.lean`)

`TMC.Fan.fan : ComputableInPolyTime ea eb f → ComputableInPolyTime ea ec g →
ComputableInPolyTime ea (fun q => encodePair (eb q.1, ec q.2)) (fun a => (f a, g a))`
for any typed input encoding `ea` and Bool output encodings. **No totality needed**: black-box machines
(such as hypotheses `P`, `Q` of a row) are only run on valid encodings. Also `firstT`, `dupT`, `swapT`,
and `fan2` (fan-out then a two-argument machine). Built on the Library's typed `Gen.first_polyTime`.

## Finite tables (`Table.lean`)

`TMC.Table.table_polyTime K f`: for any `f : List Bool → List Bool`, `x ↦ f (first K bits of x, padded
with false)` is polynomial-time (a depth-`K` decision-tree block); `tableB_polyTime` with `encodeBool`
output. Covers finite transition tables, fixed-width decoding, and Boolean logic on fixed-width inputs.

## Index machines (`Index.lean`, `Atoms.lean`)

* `TMC.Index.headOf hP j : (x, i) ↦ Nat.bits (P (j, |x|, ν i))` on `encodePair`, for any head machine `P`.
* `TMC.Atoms.fanC`: fan-out with concatenated outputs (builds calculator stacks from separate machines).
* `TMC.Atoms.pow2B_polyTime`: `2 ^ |x|`. `TMC.Atoms.sndB`, `toEB` (Bool form `pairs x ++ false :: i`).
* `TMC.Atoms.idxOf`: any address machine `addr` on the Bool form gives the `encodePair` machine
  `(x, i) ↦ padTo i (Nat.bits (addr (x, i)))`, which is exactly the shape of `idx` in the tableau rows.
* `TMC.Split.dropB a`, `takeB a`: split `(x, reads ++ i)` into the reads and `(x, i)` (input of `chk`).
* `TMC.Lookup.lookup_polyTime`: `(x, m) ↦ x.getD m false` (binary down-counter; polynomial even for huge `m`).
* `TMC.Poly.powR c` (`a ↦ a ^ c`), `lenB` (`|x|`), `nuB` (`ν i`), `stepsB c` (`2 ^ |x| * (|x|+1) ^ c + c`, the tableau step count).
* `TMC.BoolKit.boolOf`: any Boolean function of finitely many polytime bits; `andB`, `orB`, `notB`, `iteB`, `allB`.
* `TMC.Atoms.idxDemo`: `(x, i) ↦ padTo i (Nat.bits (2 ^ |x| + P (0, |x|, ν i)))` end to end.

A worked plan for the succinct-tableau row built on this toolkit: `tmc-bundle/PLAN_succinct_tableau.md`.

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
`PEqualNP.Defs.Base` (about 7600 lines including the Library pairing machines it uses, about 40 s to check). Copy what you need into a hand-in.

## Explicit time bounds (`Timed.lean`, `TimedNum.lean`)

`ComputableInPolyTime` hides the polynomial; rows that fix the step bound (`ComputableInTime … T`,
e.g. KANNAN-ILP 2b49f8e69cde, where the degree must not grow with the dimension) need it explicit.

* Every arithmetic machine has a `_time` twin with its bound: `Add.add_time` (`10n+30`),
  `Sub.sub_time` (`10n+40`), `Mul.mul_time` (`10n²+60n+70`), `Cmp.le_time`/`lt_time`/`eq_time` (`10n+30`),
  `MaxMin.max_time`/`min_time`, the calculator `Calc.addR_time`/`subR_time`/`Mul.mulR_time`,
  `Stack.*R_time`, and the frameworks `ZipN.zipN_time`, `ZipNat.zip_time`, `ZipSel.zipSel_time`, `Calc.zipNR_time`.
  (`work`-side generator: `mktime.py` turns a `_polyTime` proof into its `_time` twin.)
* `Timed`: `gfirstL_time` (typed first-component, output length bounded by a monotone function),
  `dupT_time`, `swapT_time` (`4n+4`), `firstT_time`, `fan_time`, `mono` (weaken the bound).
* `TimedNum.TB ea eb f T L`: a bundle (time `T`, output length `L`, both monotone). Combinators
  `fanC`, `comp`, `bin` with explicit formulas; bundles `addTB`, `subTB`, `mulTB`, `ltTB`, `leTB`, `eqTB`.
  Encoding note for KANNAN: the row's `G r` is literally `encodeNat r`, and `I z` is
  `decide (0 ≤ z) :: encodeNat |z| ++ [false]`.

## Signed integers in the KANNAN encoding (`IntKit.lean`)

`IntKit.I z = [decide (0 ≤ z)] ++ (z.natAbs.bits.flatMap fun d => [true, d]) ++ [false, false]` (the row's `I`).
* `sgnSplit_time`: `I z ++ rest ↦ encodeNat (bN s) ++ encodeNat |z| ++ rest` in `4n+14` steps (`bN s` = 1 if `0 ≤ z`).
* `sgnJoin_time`: `encodeNat (bN s) ++ encodeNat m ++ rest ↦ I (sgn s m) ++ rest` in `4n+14` steps
  (`sgn s m = ±m`; a negative zero is written with the nonnegative sign, as `I` requires).
So signed arithmetic is calculator arithmetic on (sign, magnitude) between a split and a join.

## Degree-tracked machines (`PolyB.lean`) and signed arithmetic (`Signed.lean`)

`PB ea eb f d` := some machine computes `f` within `c·(n+1)^d` steps with output length `≤ c·(n+1)`.
`PB.comp`, `PB.fanC`, `PB.bin` keep the degree `d` (for `d ≥ 1`); only `c` grows. So a straight-line
program of any fixed length over `+, −, ×, ≤` stays degree 2. That is the uniformity a
row like KANNAN-ILP (2b49f8e69cde) needs, where the program length depends on the dimension.

In the row's integer encoding `I`, for every `d ≥ 2`:
* `addIPB`, `subIPB`, `mulIPB`: `I z₁ ++ I z₂ ↦ I (z₁ ∘ z₂)`
* `leIPB`: `I z₁ ++ I z₂ ↦ encodeBool (z₁ ≤ z₂)`
* `diffPB`: any `P − N` from two natural-number machines goes into `I`

## Integer vectors (`VecI.lean`)

`encV v = (List.ofFn v).flatMap I` (the row's vector encoding). For every `d ≥ 2` and dimension `k`:
`projPB` (coordinate `j`), `dropVPB`, `constIPB`, `sumPB` (sum of `k` machines), `binI`, and
`dotPB k : encV u ++ encV y ↦ I (∑ j, u j * y j)`, all at the same degree `d`.

## In-place program calculus for loop bodies (`Widen.lean`, `Impl.lean`)

* `Widen.widP_run`: an `n`-stack program runs unchanged on `m ≥ n` stacks (extra stacks untouched, same steps).
* `Impl p ea eb f T L`: program `p` (8 stacks) rewrites stack 0 from `ea a ++ R` to `eb (f a) ++ R` for
  every rest `R`, in `≤ T N` steps (`N` = total length). `Impl.seq` is plain `Prog.seq`; `Impl.frame`,
  `Impl.retype`, `Impl.mono`. Because it is a `Prog`, loops are `Prog.whil` + `Run.whil_iter`.
* Ops in place: `addImpl`, `subImpl`, `mulImpl`, `pushImpl k` (1 step), `dropImpl`, `dupImpl`,
  `swapImpl`, `overImpl`, `rotImpl`; `impl6` / `impl8` package any stack-0 → stack-1 run lemma.

## Loops over records (`MoveNat`, `Loop`, `Side`, `Fold`)

* `MoveNat.moveNat_run`: move one encoded number between stacks, order kept (generic stack count).
* `Loop.loopP_run`: while stack 0 is nonempty run `body`; each pass consumes one nonempty record.
* `Side`: 9 stacks, stack 8 a side store; `up_go` runs any `Impl` program with the store untouched;
  `load_run` / `store_run` move a `K`-number state between the store and stack 0.
* `Fold.foldP_run`: given an `Impl` step `(state, record) ↦ state'` keeping the state at `K` numbers,
  `foldP` turns `rs.flatMap er` (on stack 0) with state `z₀` into state `rs.foldl g z₀`, in at most
  `|rs| · (T (B + N) + 4B + 16K + 5) + 2` steps (`B` bounds the encoded state, `N` the input).
  This handles inputs with an unbounded number of records, such as the `m` constraint rows of KANNAN-ILP.
* `FoldMain.foldMain_time`: the same as a finished `ComputableInTime` machine, `rs.flatMap er ↦ encs (rs.foldl g z₀)`
  in `N·(T (B N+N) + 4 B N + 16K + 5) + 4 B N + 8` steps (`B` a monotone bound on the state size); steps are given
  as `Fold.Step` (only length-`K` states). Demo: `FoldMain.sum_time` sums a list of any length.

## Stack scripts and a row-check demo (`StackOps`, `RowCheck`)

* `StackOps.LOp p F P T L`: program `p` maps the number stack `ws` to `F ws` (rest untouched); `LOp.seq`
  composes; ops `LOp.ofBin` (any in-place binary op), `dupL`, `swapL`, `pushL k`, and `rollL j` (bring
  the number at depth `j` to the top: deep stack access).
* `RowCheck.rowCheck_time y`: one machine reads a stream of rows `(a, d)` of any length and outputs
  whether every row has `a * y ≤ d` (a 17-op script folded over the rows).

* `FoldIn.foldIn_time`: fold whose initial state starts with a vector of `j` numbers read from the
  input head (then constants); `RowCheckIn.rowCheckIn_time`: the row check with `y` read from the input.

* `StackOps.buryL j` (inverse of roll) and `DotK.rowCheckK_time k`: for every dimension `k`, one machine
  reads `y ∈ ℕ^k` then rows `(a, d)` and decides `Σ a_i y_i ≤ d` for all rows (dot loop proved by
  induction on the coordinate count, `dotL`/`dotF_eq`).

## Row 4c13797fdedc (succinct 3-SAT tableau, piece 2): PROVED

`TMC.SuccMain.main` proves the row's exact statement (axioms: propext, Classical.choice, Quot.sound).
The standalone file `tmc-bundle/TMCBundle.lean` (imports only Mathlib and PEqualNP.Defs.Base) contains it;
to hand in, paste the bundle above the task frame and close the frame theorem with `TMC.SuccMain.main`.

Construction (files `Succ.lean`, `SuccM.lean`, `SuccMain.lean`):
* layout: witness cells `[0, 2^n)`, then one block of `B = (q+2) + k(g+3)` bits per step `t`
  (state in `q+2` bits, each write in `g+3` bits, least significant first); `c₀ = 2c + B + 1`, `a = 2(q+2) + 2k(g+3) + 1`.
* `idx l (x, i) = padTo i (Nat.bits (addr l |x| ν(i)))`: reads `st(t)`, `st(t+1)`, `wr(j,t)`, `wr(j, Q(j,n,t)-1)`
  and the witness cell `P(0,n,t) - n`; addresses built from `pow2`, `ν i`, `|x|`, `P`, `Q` with the calculator.
* `chk` = a finite Boolean function (`BoolKit.boolOf`) of the `a` read bits and the tests
  `T < t`, `t = T`, `t = 0`, `Q(j,n,t) = 0`, `P < n`, `P < n + 2^n`, and the input bit `x[P]` (`Lookup`).
* (→) `fwd`: the run's tableau `cell` is accepted at every index; (←) `bwd`: decode `st`, `wr`, `w` from any accepted
  tableau and read off the run equations.
* New general pieces: `NumKit` (sum/product/difference/compare of number-valued machines), `Fst.fstB`,
  `SuccM.readE`, `SuccM.core_congr`.
