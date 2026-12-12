import PEqualNP.TMC.ZipSel
import PEqualNP.TMC.Sub

/-! `max` and `min` on `encodeNat`. -/

namespace TMC.MaxMin
open TMC TMC.Add TMC.ZipNat TMC.Cmp TMC.ZipN TMC.ZipSel TMC.Sub

theorem val_obits_fst (stp : Bool → Bool → Bool → Bool) (A B : List Bool) : ∀ i,
    val (obits stp (fun _ x _ => x) A B i) = val (A.take i) := by
  intro i; induction i with
  | zero => simp [obits, val]
  | succ i ih => rw [val_obits_succ, val_take_succ, ih]

theorem val_obits_snd (stp : Bool → Bool → Bool → Bool) (A B : List Bool) : ∀ i,
    val (obits stp (fun _ _ y => y) A B i) = val (B.take i) := by
  intro i; induction i with
  | zero => simp [obits, val]
  | succ i ih => rw [val_obits_succ, val_take_succ, ih]

theorem max_polyTime : PEqualNP.Library.ComputableInPolyTime
    (fun p : ℕ × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.1 ++ PEqualNP.CircuitLowerBounds.encodeNat p.2)
    PEqualNP.CircuitLowerBounds.encodeNat (fun p => max p.1 p.2) := by
  refine zipSel_polyTime gtStp (fun _ x _ => x) (fun _ _ y => y) id _ (fun p => ?_)
  rw [val_obits_fst, val_obits_snd, st_gt, val_take_len _ _ (le_max_left _ _),
    val_take_len _ _ (le_max_right _ _), val_bits, val_bits]
  by_cases h : p.2 < p.1 <;> simp [h] <;> omega

/-- `max_polyTime` with its step bound kept explicit. -/
theorem max_time : PEqualNP.Library.ComputableInTime
    (fun p : ℕ × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.1 ++ PEqualNP.CircuitLowerBounds.encodeNat p.2)
    PEqualNP.CircuitLowerBounds.encodeNat (fun p => max p.1 p.2) (fun n => 10 * n + 40) := by
  refine zipSel_time gtStp (fun _ x _ => x) (fun _ _ y => y) id _ (fun p => ?_)
  rw [val_obits_fst, val_obits_snd, st_gt, val_take_len _ _ (le_max_left _ _),
    val_take_len _ _ (le_max_right _ _), val_bits, val_bits]
  by_cases h : p.2 < p.1 <;> simp [h] <;> omega

theorem min_polyTime : PEqualNP.Library.ComputableInPolyTime
    (fun p : ℕ × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.1 ++ PEqualNP.CircuitLowerBounds.encodeNat p.2)
    PEqualNP.CircuitLowerBounds.encodeNat (fun p => min p.1 p.2) := by
  refine zipSel_polyTime gtStp (fun _ _ y => y) (fun _ x _ => x) id _ (fun p => ?_)
  rw [val_obits_fst, val_obits_snd, st_gt, val_take_len _ _ (le_max_left _ _),
    val_take_len _ _ (le_max_right _ _), val_bits, val_bits]
  by_cases h : p.2 < p.1 <;> simp [h] <;> omega

/-- `min_polyTime` with its step bound kept explicit. -/
theorem min_time : PEqualNP.Library.ComputableInTime
    (fun p : ℕ × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.1 ++ PEqualNP.CircuitLowerBounds.encodeNat p.2)
    PEqualNP.CircuitLowerBounds.encodeNat (fun p => min p.1 p.2) (fun n => 10 * n + 40) := by
  refine zipSel_time gtStp (fun _ _ y => y) (fun _ x _ => x) id _ (fun p => ?_)
  rw [val_obits_fst, val_obits_snd, st_gt, val_take_len _ _ (le_max_left _ _),
    val_take_len _ _ (le_max_right _ _), val_bits, val_bits]
  by_cases h : p.2 < p.1 <;> simp [h] <;> omega

end TMC.MaxMin

#print axioms TMC.MaxMin.max_polyTime
#print axioms TMC.MaxMin.min_polyTime
