import PEqualNP.TMC.MaxMin

/-! Arithmetic facts for binary shift-and-add multiplication. -/

namespace TMC.MulMath
open TMC TMC.AddBits TMC.Add TMC.Cmp TMC.ZipN

theorem val_addc : ∀ (c : Bool) (X Y : List Bool), val (addc c X Y) = val X + val Y + c.toNat
  | c, [], [] => by cases c <;> simp [addc, val]
  | c, x :: t, [] => by
    have := val_addc (x && c) t []
    simp only [addc, val] at this ⊢
    cases x <;> cases c <;> simp at this ⊢ <;> omega
  | c, [], y :: u => by
    have := val_addc (y && c) [] u
    simp only [addc, val] at this ⊢
    cases y <;> cases c <;> simp at this ⊢ <;> omega
  | c, x :: t, y :: u => by
    have := val_addc ((x && y) || (c && (x != y))) t u
    simp only [addc, val] at this ⊢
    cases x <;> cases y <;> cases c <;> simp at this ⊢ <;> omega

theorem length_addc : ∀ (c : Bool) (X Y : List Bool), (addc c X Y).length ≤ max X.length Y.length + 1
  | c, [], [] => by cases c <;> simp [addc]
  | c, x :: t, [] => by
    have := length_addc (x && c) t []
    simp only [addc, List.length_cons, List.length_nil] at this ⊢; omega
  | c, [], y :: u => by
    have := length_addc (y && c) [] u
    simp only [addc, List.length_cons, List.length_nil] at this ⊢; omega
  | c, x :: t, y :: u => by
    have := length_addc ((x && y) || (c && (x != y))) t u
    simp only [addc, List.length_cons] at this ⊢; omega

/-- shifted multiplicand after `i` rounds -/
def Bs (B : List Bool) (i : ℕ) : List Bool := List.replicate i false ++ B

/-- partial product after `i` rounds -/
def Ps (A B : List Bool) : ℕ → List Bool
  | 0 => []
  | i + 1 => if hd0 (A.drop i) then addc false (Ps A B i) (Bs B i) else Ps A B i

theorem val_Bs (B : List Bool) (i : ℕ) : val (Bs B i) = 2 ^ i * val B := by
  induction i with
  | zero => simp [Bs]
  | succ i ih =>
    simp only [Bs, List.replicate_succ, List.cons_append, val, Bool.toNat_false, zero_add] at ih ⊢
    rw [ih, pow_succ]; ring

theorem length_Bs (B : List Bool) (i : ℕ) : (Bs B i).length = i + B.length := by simp [Bs]

theorem val_Ps (A B : List Bool) : ∀ i, val (Ps A B i) = val (A.take i) * val B := by
  intro i
  induction i with
  | zero => simp [Ps, val]
  | succ i ih =>
    rw [val_take_succ]
    cases h : hd0 (A.drop i)
    · simp [Ps, h, ih]
    · simp [Ps, h, val_addc, ih, val_Bs]; ring

theorem length_Ps (A B : List Bool) : ∀ i, (Ps A B i).length ≤ i + B.length := by
  intro i
  induction i with
  | zero => simp [Ps]
  | succ i ih =>
    simp only [Ps]
    split_ifs
    · have := length_addc false (Ps A B i) (Bs B i)
      rw [length_Bs] at this
      omega
    · omega

end TMC.MulMath
