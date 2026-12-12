import PEqualNP.TMC.RowCheck
import PEqualNP.TMC.FoldIn

/-! # Row check with the point `y` read from the input

Input: `y`, then rows `(a, d)`. Output `[y, 1]` iff `a * y ≤ d` for every row. -/

namespace TMC.RowCheckIn
open TMC Prog TMC.Impl TMC.Side TMC.Fold TMC.RowCheck PEqualNP.CircuitLowerBounds

theorem fold_ofFn (y : Fin 1 → ℕ) (rows : List (ℕ × ℕ)) :
    rows.foldl g ((List.ofFn y).reverse ++ [1]) = [y 0, if (∀ r ∈ rows, r.1 * y 0 ≤ r.2) then 1 else 0] := by
  have : (List.ofFn y).reverse ++ [1] = [y 0, 1] := by simp
  rw [this, fold_g, one_mul]

theorem rowCheckIn_time : ∃ T : ℕ → ℕ, PEqualNP.Library.ComputableInTime
    (fun q : (Fin 1 → ℕ) × List (ℕ × ℕ) => encs (List.ofFn q.1) ++ q.2.flatMap er) encs
    (fun q => [q.1 0, if (∀ r ∈ q.2, r.1 * q.1 0 ≤ r.2) then 1 else 0]) T := by
  obtain ⟨p, T, mT, hp⟩ := step
  have hS : Step er g 2 p T := by
    refine ⟨fun zs r R hz => ?_, mT⟩
    match zs, hz with
    | [y', acc], _ =>
      have := hp acc y' r.1 r.2 R
      simpa [encs, er, g, List.append_assoc] using this
  have hB : ∀ (v : Fin 1 → ℕ) (rows : List (ℕ × ℕ)) i, i ≤ rows.length →
      (encs (stt g ((List.ofFn v).reverse ++ [1]) rows i)).length ≤
        (fun N => N + 3) (encs (List.ofFn v) ++ rows.flatMap er).length := by
    intro v rows i _
    simp only [stt, fold_ofFn]
    have : (encs (List.ofFn v)).length = (encodeNat (v 0)).length := by simp [encs]
    split_ifs <;> simp [encs, encodeNat, Nat.bits] at this ⊢ <;> omega
  have h := TMC.FoldIn.foldIn_time (j := 1) er g hS
    (fun zs r hz => by match zs, hz with | [_, _], _ => rfl)
    (fun r => by simp [er, encs, encodeNat])
    [1] rfl (fun N => N + 3) (fun _ _ h => by simp only; omega) hB
  simp only [fold_ofFn] at h
  exact ⟨_, h⟩

end TMC.RowCheckIn
