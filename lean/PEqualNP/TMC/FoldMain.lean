import PEqualNP.TMC.Fold
import PEqualNP.TMC.Wrap

/-! # The fold loop as a timed machine

`foldMain K p z₀`: push the initial state `z₀` into the side store, fold `p` over the records on
the input stack, move the final state to the output stack. `foldMain_time`: an explicit
`ComputableInTime` bound for `rs ↦ rs.foldl g z₀` (input `rs.flatMap er`, output `encs (state)`). -/

namespace TMC.FoldMain
open TMC Prog TMC.Impl TMC.Side TMC.Fold PEqualNP.CircuitLowerBounds

/-- Push a list onto stack `a` (generic stack count). -/
def pushLn {n : ℕ} (a : Fin n) : List Bool → BB n → BB n
  | [], b => b
  | x :: l, b => TMC.B.pushC a x (pushLn a l b)

theorem run_pushLn {n : ℕ} (a : Fin n) (l : List Bool) (b : BB n) (v : Option Bool) (S : BS n) :
    Blk.run (pushLn a l b) (v, S) = Blk.run b (v, Function.update S a (l.reverse ++ S a)) := by
  induction l generalizing S with
  | nil => simp [pushLn]
  | cons x l ih =>
    simp only [pushLn, TMC.B.pushC, Blk.run, ih]
    congr 2; funext k
    by_cases h : k = a
    · subst h; simp
    · simp [Function.update_of_ne h]

def foldMain (K : ℕ) (p : BP 8) (z₀ : List ℕ) : BP 9 :=
  .seq (.blk (pushLn (8 : Fin 9) (encs z₀).reverse (TMC.B.clr .done)))
    (.seq (foldP K p) (.seq (moveTo (8 : Fin 9) [2]) (moveTo (2 : Fin 9) [1])))

theorem initS0 (X : List Bool) : Prog.initS (Γ := fun _ : Fin 9 => Bool) 0 X = S9 X [] := by
  funext k; fin_cases k <;> rfl

theorem initS1 (Y : List Bool) : Prog.initS (Γ := fun _ : Fin 9 => Bool) 1 Y =
    fun k : Fin 9 => if k = 1 then Y else [] := by
  funext k; fin_cases k <;> rfl

theorem len_le_flatMap {ρ : Type} (er : ρ → List Bool) (hne : ∀ r, er r ≠ []) :
    ∀ rs : List ρ, rs.length ≤ (rs.flatMap er).length
  | [] => by simp
  | r :: rs => by
    have := List.length_pos_iff.2 (hne r)
    have ih := len_le_flatMap er hne rs
    simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega

variable {ρ : Type} (er : ρ → List Bool) (g : List ℕ → ρ → List ℕ)

/-- **The fold loop as a timed machine.** `B` bounds every intermediate encoded state. -/
theorem foldMain_time {K : ℕ} {p : BP 8} {T : ℕ → ℕ}
    (hp : Step er g K p T)
    (hK : ∀ zs r, zs.length = K → (g zs r).length = K) (hne : ∀ r, er r ≠ [])
    (z₀ : List ℕ) (hz₀ : z₀.length = K) (B : ℕ → ℕ) (mB : Monotone B)
    (hB : ∀ (rs : List ρ) i, i ≤ rs.length → (encs (stt g z₀ rs i)).length ≤ B (rs.flatMap er).length) :
    PEqualNP.Library.ComputableInTime (fun rs : List ρ => rs.flatMap er) encs (fun rs => rs.foldl g z₀)
      (fun N => N * (T (B N + N) + 4 * B N + 16 * K + 5) + 4 * B N + 8) := by
  refine computableInTime (Γ := fun _ : Fin 9 => Bool) (σ := Option Bool) _ _ _ (foldMain K p z₀) 0 1 none
    (Equiv.refl _) (Equiv.refl _) _ (fun rs => ?_)
  simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS0, initS1]
  obtain ⟨t, ht, hr⟩ := foldP_run er g hp hK hne z₀ hz₀ rs (B (rs.flatMap er).length) (fun i hi => hB rs i hi) none
  -- prelude
  have h1 := Run.blk (pushLn (8 : Fin 9) (encs z₀).reverse (TMC.B.clr .done)) (none, S9 (rs.flatMap er) [])
  have e1 : Blk.run (pushLn (8 : Fin 9) (encs z₀).reverse (TMC.B.clr .done)) (none, S9 (rs.flatMap er) []) =
      (none, S9 (rs.flatMap er) (encs z₀)) := by
    rw [run_pushLn]; simp only [TMC.B.clr, Blk.run]; congr 1
    funext k; fin_cases k <;> simp [S9, Function.update_apply]
  rw [e1] at h1
  -- postlude
  set Y := encs (rs.foldl g z₀)
  have h3 := moveTo_run (8 : Fin 9) [2] (by decide) (by simp) none (S9 [] Y)
  have e3 : moveToS (8 : Fin 9) [2] (S9 [] Y) = fun k : Fin 9 => if k = 2 then Y.reverse else [] := by
    funext k; fin_cases k <;> simp [moveToS, S9, Function.update_apply]
  rw [e3] at h3
  have h4 := moveTo_run (2 : Fin 9) [1] (by decide) (by simp) none (fun k : Fin 9 => if k = 2 then Y.reverse else [])
  have e4 : moveToS (2 : Fin 9) [1] (fun k : Fin 9 => if k = 2 then Y.reverse else []) =
      fun k : Fin 9 => if k = 1 then Y else [] := by
    funext k; fin_cases k <;> simp [moveToS]
  rw [e4] at h4
  refine ⟨_, ?_, Run.seq h1 (Run.seq hr (Run.seq h3 h4))⟩
  -- time: |rs| ≤ N since records are nonempty; |Y| ≤ B
  have hY : Y.length ≤ B (rs.flatMap er).length := by
    have := hB rs rs.length le_rfl; simpa [stt] using this
  have hrs : rs.length ≤ (rs.flatMap er).length := len_le_flatMap er hne rs
  have hmono : rs.length * (T (B (rs.flatMap er).length + (rs.flatMap er).length) + 4 * B (rs.flatMap er).length + 16 * K + 5) ≤
      (rs.flatMap er).length * (T (B (rs.flatMap er).length + (rs.flatMap er).length) + 4 * B (rs.flatMap er).length + 16 * K + 5) :=
    Nat.mul_le_mul_right _ hrs
  have hs8 : (S9 [] Y 8).length = Y.length := by simp [S9, Function.update_apply]
  simp only [hs8, if_true, List.length_reverse]
  omega

/-! ## Demo: the sum of an unbounded list of numbers -/

/-- One-number state `[acc]`, record `a`: `acc ↦ acc + a`. -/
def sumG (zs : List ℕ) (a : ℕ) : List ℕ := [zs.headD 0 + a]

theorem sumStep : Step encodeNat sumG 1 (lift6 (TMC.Calc.progNR (fun c x y => TMC.Add.maj x y c)
    (fun c x y => TMC.Add.sbit x y c) TMC.Add.cst (fun _ => false))) (fun N => 12 * N + 50) := by
  refine ⟨fun zs a R hz => ?_, TimedNum.monoLin 12 50⟩
  obtain ⟨z, rfl⟩ : ∃ z, zs = [z] := by
    match zs, hz with
    | [z], _ => exact ⟨z, rfl⟩
  obtain ⟨t, ht, h⟩ := addImpl.go (z, a) R
  exact ⟨t, by simpa [encs, E2N] using ht, by simpa [encs, E2N, sumG] using h⟩

theorem sumG_fold : ∀ (rs : List ℕ) (z : ℕ), rs.foldl sumG [z] = [z + rs.sum]
  | [], z => by simp
  | a :: rs, z => by
    rw [List.foldl_cons, show sumG [z] a = [z + a] from rfl, sumG_fold rs (z + a)]
    simp [List.sum_cons]; omega

theorem stt_sum (rs : List ℕ) (i : ℕ) : stt sumG [0] rs i = [(rs.take i).sum] := by
  simp [stt, sumG_fold]

theorem size_sum_le : ∀ rs : List ℕ, rs.sum.size ≤ (rs.flatMap encodeNat).length
  | [] => by simp
  | a :: rs => by
    have h1 := TimedNum.size_add_le a rs.sum
    have h2 := size_sum_le rs
    have h3 := TimedNum.len_encodeNat a
    simp only [List.sum_cons, List.flatMap_cons, List.length_append]
    have : max a.size rs.sum.size ≤ a.size + rs.sum.size := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    omega

theorem len_take_flatMap (rs : List ℕ) (i : ℕ) :
    ((rs.take i).flatMap encodeNat).length ≤ (rs.flatMap encodeNat).length := by
  conv_rhs => rw [← List.take_append_drop i rs]
  rw [List.flatMap_append, List.length_append]
  exact Nat.le_add_right _ _

/-- **Demo**: summing a list of any length, as one timed machine (`N` = input length). -/
theorem sum_time : PEqualNP.Library.ComputableInTime (fun rs : List ℕ => rs.flatMap encodeNat) encs
    (fun rs => [rs.sum]) (fun N => N * ((12 * ((2 * N + 1) + N) + 50) + 4 * (2 * N + 1) + 16 * 1 + 5) +
      4 * (2 * N + 1) + 8) := by
  have h := foldMain_time encodeNat sumG sumStep (fun zs r hz => rfl) (fun r => by simp [encodeNat])
    [0] rfl (fun N => 2 * N + 1) (TimedNum.monoLin 2 1) (fun rs i _ => ?_)
  · have e : ∀ rs : List ℕ, rs.foldl sumG [0] = [rs.sum] := fun rs => by simp [sumG_fold]
    simp only [e] at h
    exact h
  · rw [stt_sum]
    have := size_sum_le (rs.take i)
    have := len_take_flatMap rs i
    simp only [encs, List.flatMap_cons, List.flatMap_nil, List.append_nil, TimedNum.len_encodeNat]
    omega

end TMC.FoldMain