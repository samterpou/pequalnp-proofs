import PEqualNP.TMC.ZipNat

/-! Comparison of `encodeNat` numbers via the lockstep transducer. -/

namespace TMC.Cmp
open TMC TMC.Add TMC.ZipNat

/-- Little-endian value of a bit list. -/
def val : List Bool → ℕ
  | [] => 0
  | x :: t => x.toNat + 2 * val t

theorem val_bits (a : ℕ) : val (Nat.bits a) = a := by
  induction a using Nat.binaryRec with
  | zero => rfl
  | bit b k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · cases b <;> simp [Nat.bit, val]
    · rw [Nat.bits_append_bit _ _ (by omega)]
      cases b <;> simp [Nat.bit, val, ih] <;> (try omega)

theorem val_take_lt (A : List Bool) : ∀ i, val (A.take i) < 2 ^ i := by
  induction A with
  | nil => intro i; simp [val]
  | cons x t ih =>
    intro i
    rcases i with _ | i
    · simp [val]
    · simp only [List.take_succ_cons, val, pow_succ]
      have := ih i
      cases x <;> simp <;> omega

theorem val_take_succ (A : List Bool) : ∀ i,
    val (A.take (i + 1)) = val (A.take i) + 2 ^ i * (hd0 (A.drop i)).toNat := by
  induction A with
  | nil => intro i; simp [val, hd0]
  | cons x t ih =>
    intro i
    rcases i with _ | i
    · simp [val, hd0]
    · simp only [List.take_succ_cons, List.drop_succ_cons, val, ih i, pow_succ]
      ring

theorem val_take_len (A : List Bool) (i : ℕ) (h : A.length ≤ i) : val (A.take i) = val A := by
  rw [List.take_of_length_le h]

theorem flatMap_nil' (l : List ℕ) : l.flatMap (fun _ => ([] : List Bool)) = [] := by
  induction l <;> simp_all

/-! ### `a ≤ b` -/

def gtStp (c x y : Bool) : Bool := (x && !y) || (c && (x == y))

theorem st_gt (A B : List Bool) : ∀ i,
    st gtStp A B i = decide (val (B.take i) < val (A.take i)) := by
  intro i
  induction i with
  | zero => simp [st]
  | succ i ih =>
    simp only [st, ih, val_take_succ]
    have ha := val_take_lt A i
    have hb := val_take_lt B i
    generalize val (A.take i) = va at *
    generalize val (B.take i) = vb at *
    generalize hP : 2 ^ i = P at *
    cases hd0 (A.drop i) <;> cases hd0 (B.drop i) <;> simp [gtStp] <;> omega

theorem le_polyTime : PEqualNP.Library.ComputableInPolyTime
    (fun p : ℕ × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.1 ++ PEqualNP.CircuitLowerBounds.encodeNat p.2)
    Computability.encodeBool (fun p => decide (p.1 ≤ p.2)) := by
  refine zip_polyTime gtStp (fun _ _ _ => []) (fun c => [!c]) Computability.encodeBool _
    (by simp) (by simp) (fun p => ?_)
  simp only [zipOut, show oz gtStp (fun _ _ _ => []) (Nat.bits p.1) (Nat.bits p.2) = fun _ => [] from rfl,
    flatMap_nil', List.nil_append, st_gt]
  rw [val_take_len _ _ (le_max_left _ _), val_take_len _ _ (le_max_right _ _), val_bits, val_bits]
  simp only [Computability.encodeBool, List.cons.injEq, and_true]
  by_cases h : p.1 ≤ p.2 <;> simp [h] <;> omega

/-- `le_polyTime` with its step bound kept explicit. -/
theorem le_time : PEqualNP.Library.ComputableInTime
    (fun p : ℕ × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.1 ++ PEqualNP.CircuitLowerBounds.encodeNat p.2)
    Computability.encodeBool (fun p => decide (p.1 ≤ p.2)) (fun n => 10 * n + 30) := by
  refine zip_time gtStp (fun _ _ _ => []) (fun c => [!c]) Computability.encodeBool _
    (by simp) (by simp) (fun p => ?_)
  simp only [zipOut, show oz gtStp (fun _ _ _ => []) (Nat.bits p.1) (Nat.bits p.2) = fun _ => [] from rfl,
    flatMap_nil', List.nil_append, st_gt]
  rw [val_take_len _ _ (le_max_left _ _), val_take_len _ _ (le_max_right _ _), val_bits, val_bits]
  simp only [Computability.encodeBool, List.cons.injEq, and_true]
  by_cases h : p.1 ≤ p.2 <;> simp [h] <;> omega

/-! ### `a < b` -/

def geStp (c x y : Bool) : Bool := (x && !y) || (!x && !y && c) || (x && y && c)

theorem lt_polyTime : PEqualNP.Library.ComputableInPolyTime
    (fun p : ℕ × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.1 ++ PEqualNP.CircuitLowerBounds.encodeNat p.2)
    Computability.encodeBool (fun p => decide (p.1 < p.2)) := by
  -- a < b ↔ ¬ (b ≤ a): run `gtStp` with the roles swapped
  refine zip_polyTime (fun c x y => gtStp c y x) (fun _ _ _ => []) (fun c => [c]) Computability.encodeBool _
    (by simp) (by simp) (fun p => ?_)
  have hsw : ∀ i, st (fun c x y => gtStp c y x) (Nat.bits p.1) (Nat.bits p.2) i =
      st gtStp (Nat.bits p.2) (Nat.bits p.1) i := by
    intro i; induction i with
    | zero => rfl
    | succ i ih => simp only [st, ih]
  simp only [zipOut, show oz (fun c x y => gtStp c y x) (fun _ _ _ => []) (Nat.bits p.1) (Nat.bits p.2) =
    fun _ => [] from rfl, flatMap_nil', List.nil_append, hsw, st_gt]
  rw [val_take_len _ _ (le_max_right _ _), val_take_len _ _ (le_max_left _ _), val_bits, val_bits]
  simp [Computability.encodeBool]

/-- `lt_polyTime` with its step bound kept explicit. -/
theorem lt_time : PEqualNP.Library.ComputableInTime
    (fun p : ℕ × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.1 ++ PEqualNP.CircuitLowerBounds.encodeNat p.2)
    Computability.encodeBool (fun p => decide (p.1 < p.2)) (fun n => 10 * n + 30) := by
  -- a < b ↔ ¬ (b ≤ a): run `gtStp` with the roles swapped
  refine zip_time (fun c x y => gtStp c y x) (fun _ _ _ => []) (fun c => [c]) Computability.encodeBool _
    (by simp) (by simp) (fun p => ?_)
  have hsw : ∀ i, st (fun c x y => gtStp c y x) (Nat.bits p.1) (Nat.bits p.2) i =
      st gtStp (Nat.bits p.2) (Nat.bits p.1) i := by
    intro i; induction i with
    | zero => rfl
    | succ i ih => simp only [st, ih]
  simp only [zipOut, show oz (fun c x y => gtStp c y x) (fun _ _ _ => []) (Nat.bits p.1) (Nat.bits p.2) =
    fun _ => [] from rfl, flatMap_nil', List.nil_append, hsw, st_gt]
  rw [val_take_len _ _ (le_max_right _ _), val_take_len _ _ (le_max_left _ _), val_bits, val_bits]
  simp [Computability.encodeBool]

/-! ### `a = b` -/

def neStp (c x y : Bool) : Bool := c || (x != y)

theorem st_ne (A B : List Bool) : ∀ i,
    st neStp A B i = decide (val (A.take i) ≠ val (B.take i)) := by
  intro i
  induction i with
  | zero => simp [st]
  | succ i ih =>
    simp only [st, ih, val_take_succ]
    have ha := val_take_lt A i
    have hb := val_take_lt B i
    generalize val (A.take i) = va at *
    generalize val (B.take i) = vb at *
    generalize hP : 2 ^ i = P at *
    cases hd0 (A.drop i) <;> cases hd0 (B.drop i) <;> simp [neStp] <;> omega

theorem eq_polyTime : PEqualNP.Library.ComputableInPolyTime
    (fun p : ℕ × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.1 ++ PEqualNP.CircuitLowerBounds.encodeNat p.2)
    Computability.encodeBool (fun p => decide (p.1 = p.2)) := by
  refine zip_polyTime neStp (fun _ _ _ => []) (fun c => [!c]) Computability.encodeBool _
    (by simp) (by simp) (fun p => ?_)
  simp only [zipOut, show oz neStp (fun _ _ _ => []) (Nat.bits p.1) (Nat.bits p.2) = fun _ => [] from rfl,
    flatMap_nil', List.nil_append, st_ne]
  rw [val_take_len _ _ (le_max_left _ _), val_take_len _ _ (le_max_right _ _), val_bits, val_bits]
  simp [Computability.encodeBool]

/-- `eq_polyTime` with its step bound kept explicit. -/
theorem eq_time : PEqualNP.Library.ComputableInTime
    (fun p : ℕ × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.1 ++ PEqualNP.CircuitLowerBounds.encodeNat p.2)
    Computability.encodeBool (fun p => decide (p.1 = p.2)) (fun n => 10 * n + 30) := by
  refine zip_time neStp (fun _ _ _ => []) (fun c => [!c]) Computability.encodeBool _
    (by simp) (by simp) (fun p => ?_)
  simp only [zipOut, show oz neStp (fun _ _ _ => []) (Nat.bits p.1) (Nat.bits p.2) = fun _ => [] from rfl,
    flatMap_nil', List.nil_append, st_ne]
  rw [val_take_len _ _ (le_max_left _ _), val_take_len _ _ (le_max_right _ _), val_bits, val_bits]
  simp [Computability.encodeBool]

end TMC.Cmp

#print axioms TMC.Cmp.le_polyTime
#print axioms TMC.Cmp.lt_polyTime
#print axioms TMC.Cmp.eq_polyTime
