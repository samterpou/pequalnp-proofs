import PEqualNP.TMC.ZipN

/-! Truncated subtraction `a - b` on `encodeNat`, and bitwise OR. -/

namespace TMC.Sub
open TMC TMC.Add TMC.ZipNat TMC.Cmp TMC.ZipN

def bor (c x y : Bool) : Bool := (!x && y) || ((x == y) && c)
def dif (c x y : Bool) : Bool := xor (xor x y) c

theorem val_obits_succ (stp o : Bool → Bool → Bool → Bool) (A B : List Bool) (i : ℕ) :
    val (obits stp o A B (i + 1)) = val (obits stp o A B i) +
      2 ^ i * (o (st stp A B i) (hd0 (A.drop i)) (hd0 (B.drop i))).toNat := by
  simp only [obits, List.range_succ, List.map_append, List.map_cons, List.map_nil, val_append,
    List.length_map, List.length_range, val]
  ring

theorem val_obits_lt (stp o : Bool → Bool → Bool → Bool) (A B : List Bool) :
    ∀ i, val (obits stp o A B i) < 2 ^ i := by
  intro i
  induction i with
  | zero => simp [obits, val]
  | succ i ih =>
    rw [val_obits_succ, pow_succ]
    cases (o (st stp A B i) (hd0 (A.drop i)) (hd0 (B.drop i))) <;> simp <;> omega

theorem sub_inv (A B : List Bool) : ∀ i,
    val (A.take i) + 2 ^ i * (st bor A B i).toNat = val (B.take i) + val (obits bor dif A B i) := by
  intro i
  induction i with
  | zero => simp [st, obits, val]
  | succ i ih =>
    simp only [st, val_take_succ, val_obits_succ, pow_succ]
    generalize val (A.take i) = va at *
    generalize val (B.take i) = vb at *
    generalize val (obits bor dif A B i) = vo at *
    generalize 2 ^ i = P at *
    cases h : st bor A B i <;> rw [h] at ih <;>
      cases hd0 (A.drop i) <;> cases hd0 (B.drop i) <;> simp [bor, dif] at ih ⊢ <;> omega

theorem sub_polyTime : PEqualNP.Library.ComputableInPolyTime
    (fun p : ℕ × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.1 ++ PEqualNP.CircuitLowerBounds.encodeNat p.2)
    PEqualNP.CircuitLowerBounds.encodeNat (fun p => p.1 - p.2) := by
  refine zipN_polyTime bor dif (fun _ => []) id _ (by simp) (fun p => ?_)
  have hi := sub_inv (Nat.bits p.1) (Nat.bits p.2) (max (Nat.bits p.1).length (Nat.bits p.2).length)
  have hl := val_obits_lt bor dif (Nat.bits p.1) (Nat.bits p.2) (max (Nat.bits p.1).length (Nat.bits p.2).length)
  rw [val_take_len _ _ (le_max_left _ _), val_take_len _ _ (le_max_right _ _), val_bits, val_bits] at hi
  simp only [resN, List.append_nil, id]
  generalize val (obits bor dif (Nat.bits p.1) (Nat.bits p.2) _) = vo at *
  generalize 2 ^ _ = P at *
  cases h : st bor (Nat.bits p.1) (Nat.bits p.2) (max (Nat.bits p.1).length (Nat.bits p.2).length) <;>
    simp [h] at hi ⊢ <;> omega

/-- `sub_polyTime` with its step bound kept explicit. -/
theorem sub_time : PEqualNP.Library.ComputableInTime
    (fun p : ℕ × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.1 ++ PEqualNP.CircuitLowerBounds.encodeNat p.2)
    PEqualNP.CircuitLowerBounds.encodeNat (fun p => p.1 - p.2) (fun n => 10 * n + 40) := by
  refine zipN_time bor dif (fun _ => []) id _ (by simp) (fun p => ?_)
  have hi := sub_inv (Nat.bits p.1) (Nat.bits p.2) (max (Nat.bits p.1).length (Nat.bits p.2).length)
  have hl := val_obits_lt bor dif (Nat.bits p.1) (Nat.bits p.2) (max (Nat.bits p.1).length (Nat.bits p.2).length)
  rw [val_take_len _ _ (le_max_left _ _), val_take_len _ _ (le_max_right _ _), val_bits, val_bits] at hi
  simp only [resN, List.append_nil, id]
  generalize val (obits bor dif (Nat.bits p.1) (Nat.bits p.2) _) = vo at *
  generalize 2 ^ _ = P at *
  cases h : st bor (Nat.bits p.1) (Nat.bits p.2) (max (Nat.bits p.1).length (Nat.bits p.2).length) <;>
    simp [h] at hi ⊢ <;> omega

end TMC.Sub

#print axioms TMC.Sub.sub_polyTime
