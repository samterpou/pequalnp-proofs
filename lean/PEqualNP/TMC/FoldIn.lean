import PEqualNP.TMC.FoldMain

/-! # Fold with part of the state read from the input

Input: a vector `v` of `j` numbers, then a stream of records. The initial state is
`(List.ofFn v).reverse ++ c` (the vector, then constants `c`). -/

namespace TMC.FoldIn
open TMC Prog TMC.Impl TMC.Side TMC.Fold TMC.FoldMain PEqualNP.CircuitLowerBounds

def foldIn (K : ℕ) (p : BP 8) (j : ℕ) (c : List ℕ) : BP 9 :=
  .seq (.blk (pushLn (8 : Fin 9) (encs c).reverse (TMC.B.clr .done)))
    (.seq (moveN (0 : Fin 9) 8 2 j)
      (.seq (foldP K p) (.seq (moveTo (8 : Fin 9) [2]) (moveTo (2 : Fin 9) [1]))))

variable {ρ : Type} (er : ρ → List Bool) (g : List ℕ → ρ → List ℕ)

theorem foldIn_time {K j : ℕ} {p : BP 8} {T : ℕ → ℕ}
    (hp : Step er g K p T)
    (hK : ∀ zs r, zs.length = K → (g zs r).length = K) (hne : ∀ r, er r ≠ [])
    (c : List ℕ) (hc : j + c.length = K) (B : ℕ → ℕ) (mB : Monotone B)
    (hB : ∀ (v : Fin j → ℕ) (rs : List ρ) i, i ≤ rs.length →
      (encs (stt g ((List.ofFn v).reverse ++ c) rs i)).length ≤ B (encs (List.ofFn v) ++ rs.flatMap er).length) :
    PEqualNP.Library.ComputableInTime (fun q : (Fin j → ℕ) × List ρ => encs (List.ofFn q.1) ++ q.2.flatMap er)
      encs (fun q => q.2.foldl g ((List.ofFn q.1).reverse ++ c))
      (fun N => N * (T (B N + N) + 4 * B N + 16 * K + 5) + 4 * B N + 2 * N + 8 * j + 10) := by
  refine computableInTime (Γ := fun _ : Fin 9 => Bool) (σ := Option Bool) _ _ _ (foldIn K p j c) 0 1 none
    (Equiv.refl _) (Equiv.refl _) _ (fun q => ?_)
  simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS0, initS1]
  obtain ⟨v, rs⟩ := q
  simp only
  set ys := List.ofFn v
  set F := rs.flatMap er
  set N := (encs ys ++ F).length
  have hys : ys.length = j := by simp [ys]
  have hz : (ys.reverse ++ c).length = K := by simp [hys]; omega
  obtain ⟨t, ht, hr⟩ := foldP_run er g hp hK hne (ys.reverse ++ c) hz rs (B N) (fun i hi => hB v rs i hi) none
  -- prelude: constants into the store
  have h1 := Run.blk (pushLn (8 : Fin 9) (encs c).reverse (TMC.B.clr .done)) (none, S9 (encs ys ++ F) [])
  have e1 : Blk.run (pushLn (8 : Fin 9) (encs c).reverse (TMC.B.clr .done)) (none, S9 (encs ys ++ F) []) =
      (none, S9 (encs ys ++ F) (encs c)) := by
    rw [run_pushLn]; simp only [TMC.B.clr, Blk.run]; congr 1
    funext k; fin_cases k <;> simp [S9, Function.update_apply]
  rw [e1] at h1
  -- the input vector into the store
  have h2 := moveN_run (0 : Fin 9) 8 2 (by decide) (by decide) (by decide) ys F none (S9 (encs ys ++ F) (encs c))
    (by simp [S9])
  have e2 : Function.update (Function.update (S9 (encs ys ++ F) (encs c)) 0 F) 8
      (encs ys.reverse ++ S9 (encs ys ++ F) (encs c) 8) = S9 F (encs (ys.reverse ++ c)) := by
    funext k; fin_cases k <;> simp [S9, Function.update_apply, encs]
  rw [e2, hys] at h2
  -- postlude
  set Y := encs (rs.foldl g (ys.reverse ++ c))
  have h3 := moveTo_run (8 : Fin 9) [2] (by decide) (by simp) none (S9 [] Y)
  have e3 : moveToS (8 : Fin 9) [2] (S9 [] Y) = fun k : Fin 9 => if k = 2 then Y.reverse else [] := by
    funext k; fin_cases k <;> simp [moveToS, S9, Function.update_apply]
  rw [e3] at h3
  have h4 := moveTo_run (2 : Fin 9) [1] (by decide) (by simp) none (fun k : Fin 9 => if k = 2 then Y.reverse else [])
  have e4 : moveToS (2 : Fin 9) [1] (fun k : Fin 9 => if k = 2 then Y.reverse else []) =
      fun k : Fin 9 => if k = 1 then Y else [] := by
    funext k; fin_cases k <;> simp [moveToS]
  rw [e4] at h4
  refine ⟨_, ?_, Run.seq h1 (Run.seq h2 (Run.seq hr (Run.seq h3 h4)))⟩
  -- time
  have hY : Y.length ≤ B N := by
    have := hB v rs rs.length le_rfl
    rw [show stt g (ys.reverse ++ c) rs rs.length = rs.foldl g (ys.reverse ++ c) by simp [stt]] at this
    exact this
  have hrs : rs.length ≤ F.length := len_le_flatMap er hne rs
  have hFN : F.length ≤ N := by simp [N]
  have hTm : T (B N + F.length) ≤ T (B N + N) := hp.mT (by omega)
  have hmono : rs.length * (T (B N + F.length) + 4 * B N + 16 * K + 5) ≤
      N * (T (B N + N) + 4 * B N + 16 * K + 5) :=
    Nat.mul_le_mul (hrs.trans hFN) (by omega)
  have mv := move_time ys
  rw [hys] at mv
  have hyN : (encs ys).length ≤ N := by simp [N]
  have hs8 : (S9 [] Y 8).length = Y.length := by simp [S9, Function.update_apply]
  simp only [hs8, if_true, List.length_reverse]
  change t ≤ rs.length * (T (B N + F.length) + 4 * B N + 16 * K + 5) + 2 at ht
  omega

end TMC.FoldIn
