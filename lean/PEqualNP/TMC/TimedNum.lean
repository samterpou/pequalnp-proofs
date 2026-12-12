import PEqualNP.TMC.Timed
import PEqualNP.TMC.NumKit

/-! # Timed number-valued machines

`TB ea eb f T L`: `f` is computed within the monotone time `T`, and its encoded output has length at
most the monotone `L` of the encoded input length. Combinators build bundles with explicit `T`, `L`,
so a final bound such as `(n+2)^(a(n+1)) (l+1)^a` (KANNAN-ILP, 2b49f8e69cde) can be checked by `mono`.
-/

namespace TMC.TimedNum
open TMC.Timed PEqualNP.Library PEqualNP.Library.Machines PEqualNP.CircuitLowerBounds

/-- A timed machine bundle. -/
structure TB {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (f : α → β) (T L : ℕ → ℕ) :
    Prop where
  run : ComputableInTime ea eb f T
  mT : Monotone T
  mL : Monotone L
  len : ∀ a, (eb (f a)).length ≤ L (ea a).length

/-- Weaken time and length bounds. -/
theorem TB.mono' {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    {T L T' L' : ℕ → ℕ} (h : TB ea eb f T L) (mT : Monotone T') (mL : Monotone L')
    (hT : ∀ n, T n ≤ T' n) (hL : ∀ n, L n ≤ L' n) : TB ea eb f T' L' :=
  ⟨mono h.run hT, mT, mL, fun a => (h.len a).trans (hL _)⟩

private theorem fm_some {α β γ : Type} (h : α → β) (φ : β → Option γ) (g : α → γ)
    (hφ : ∀ a, φ (h a) = some (g a)) (l : List α) : (l.map h).filterMap φ = l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [hφ, ih]

/-- Typed concatenation of a pair in `4 n + 4` steps. -/
theorem appendT_time {β γ : Type} (eb : β → List Bool) (ec : γ → List Bool) :
    ComputableInTime (fun q : β × γ => encodePair (eb q.1, ec q.2))
      (fun q : β × γ => eb q.1 ++ ec q.2) (fun q => q) (fun n => 4 * n + 4) := by
  refine PEqualNP.Library.Evasion.tp_time _ _ _
    (fun s : Bool ⊕ Bool => Sum.elim (fun b => some b) (fun b => some b) s)
    (fun _ => none) true ?_
  rintro ⟨x, w⟩
  simp only [encodePair, List.filterMap_append]
  have hn : ∀ l : List (Bool ⊕ Bool), l.filterMap (fun _ => (none : Option Bool)) = [] := by
    intro l; induction l <;> simp_all
  rw [hn, hn, fm_some Sum.inl _ (fun b => b) (fun _ => rfl) (eb x),
    fm_some Sum.inr _ (fun b => b) (fun _ => rfl) (ec w)]
  simp

/-- The fan-out time bound, as a function. -/
def fanT (Tf Tg Lf Lg : ℕ → ℕ) (n : ℕ) : ℕ :=
  let B := 2 * n + Lf (2 * n) + Lg (2 * n + Lf (2 * n))
  Tf B + Tg B + 40 * B + 40

theorem fanT_mono {Tf Tg Lf Lg : ℕ → ℕ} (a : Monotone Tf) (b : Monotone Tg) (c : Monotone Lf)
    (d : Monotone Lg) : Monotone (fanT Tf Tg Lf Lg) := by
  intro x y h
  have h1 : Lf (2 * x) ≤ Lf (2 * y) := c (by omega)
  have h2 : Lg (2 * x + Lf (2 * x)) ≤ Lg (2 * y + Lf (2 * y)) := d (by omega)
  have h3 := a (show 2 * x + Lf (2 * x) + Lg (2 * x + Lf (2 * x)) ≤
    2 * y + Lf (2 * y) + Lg (2 * y + Lf (2 * y)) by omega)
  have h4 := b (show 2 * x + Lf (2 * x) + Lg (2 * x + Lf (2 * x)) ≤
    2 * y + Lf (2 * y) + Lg (2 * y + Lf (2 * y)) by omega)
  simp only [fanT]
  omega

/-- **Timed concatenated fan-out** `a ↦ eb (f a) ++ ec (g a)`. -/
theorem fanC {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : α → γ} {Tf Tg Lf Lg : ℕ → ℕ}
    (hf : TB ea eb f Tf Lf) (hg : TB ea ec g Tg Lg) :
    TB ea (fun q : β × γ => eb q.1 ++ ec q.2) (fun a => (f a, g a))
      (fun n => fanT Tf Tg Lf Lg n + 6 * (Lf n + Lg n) + 6) (fun n => Lf n + Lg n) := by
  have F := fan_time hf.mT hg.mT hf.mL hg.mL hf.len hg.len hf.run hg.run
  have mA : Monotone (fun n : ℕ => 4 * n + 4) := by intro a b h; simp only; omega
  have C := comp_time _ _ _ _ _ _ _ (fun n => Lf n + Lg n) F (appendT_time eb ec) mA
    (fun a => by simp only [len_pair]; have := hf.len a; have := hg.len a; omega)
  refine ⟨mono C (fun n => ?_), ?_, ?_, ?_⟩
  · simp only [fanT]; omega
  · intro x y h
    have := fanT_mono hf.mT hg.mT hf.mL hg.mL h
    have := hf.mL h; have := hg.mL h
    simp only; omega
  · intro x y h; have := hf.mL h; have := hg.mL h; simp only; omega
  · intro a; simp only [List.length_append]; have := hf.len a; have := hg.len a; omega

/-- Apply a timed machine after another. -/
theorem comp {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} {T1 L1 T2 L2 : ℕ → ℕ}
    (h1 : TB ea eb f T1 L1) (h2 : TB eb ec g T2 L2) :
    TB ea ec (fun a => g (f a)) (fun n => T1 n + (2 * L1 n + 2) + T2 (L1 n)) (fun n => L2 (L1 n)) := by
  refine ⟨comp_time _ _ _ _ _ _ _ L1 h1.run h2.run h2.mT h1.len, ?_, ?_, ?_⟩
  · intro x y h
    have := h1.mT h; have := h1.mL h; have := h2.mT (h1.mL h)
    simp only; omega
  · intro x y h; exact h2.mL (h1.mL h)
  · intro a; exact (h2.len (f a)).trans (h2.mL (h1.len a))

/-- **Binary operation on two number-valued machines**. -/
theorem bin {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {op : ℕ × ℕ → β}
    {f g : α → ℕ} {To Lo Tf Tg Lf Lg : ℕ → ℕ}
    (hop : TB NumKit.E2N eb op To Lo) (hf : TB ea encodeNat f Tf Lf) (hg : TB ea encodeNat g Tg Lg) :
    TB ea eb (fun a => op (f a, g a))
      (fun n => (fanT Tf Tg Lf Lg n + 6 * (Lf n + Lg n) + 6) + (2 * (Lf n + Lg n) + 2) +
        To (Lf n + Lg n)) (fun n => Lo (Lf n + Lg n)) :=
  comp (fanC hf hg) hop

theorem len_encodeNat (a : ℕ) : (encodeNat a).length = 2 * a.size + 1 := by
  simp [encodeNat, Nat.size_eq_bits_len]; ring

theorem size_add_le (a b : ℕ) : (a + b).size ≤ max a.size b.size + 1 := by
  rw [Nat.size_le]
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  have h1 : 2 ^ a.size ≤ 2 ^ max a.size b.size := Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
  have h2 : 2 ^ b.size ≤ 2 ^ max a.size b.size := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
  rw [pow_succ]; omega

theorem size_mul_le (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)

theorem size_sub_le (a b : ℕ) : (a - b).size ≤ a.size := Nat.size_le_size (Nat.sub_le a b)

theorem monoLin (c d : ℕ) : Monotone (fun n : ℕ => c * n + d) := by
  intro x y h; simp only; exact Nat.add_le_add_right (Nat.mul_le_mul_left c h) d

/-- Addition: `10 n + 30` steps, output at most `n + 2`. -/
theorem addTB : TB NumKit.E2N encodeNat (fun p : ℕ × ℕ => p.1 + p.2) (fun n => 10 * n + 30)
    (fun n => 1 * n + 2) :=
  ⟨TMC.Add.add_time, monoLin 10 30, monoLin 1 2, fun p => by
    simp only [NumKit.E2N, List.length_append, len_encodeNat]
    have := size_add_le p.1 p.2
    have := max_le_add_of_nonneg (Nat.zero_le p.1.size) (Nat.zero_le p.2.size)
    omega⟩

/-- Multiplication: `10 n^2 + 60 n + 70` steps, output at most `n`. -/
theorem mulTB : TB NumKit.E2N encodeNat (fun p : ℕ × ℕ => p.1 * p.2)
    (fun n => 10 * n ^ 2 + 60 * n + 70) (fun n => 1 * n + 0) :=
  ⟨TMC.Mul.mul_time, fun x y h => by have := Nat.pow_le_pow_left h 2; show 10 * x ^ 2 + 60 * x + 70 ≤ 10 * y ^ 2 + 60 * y + 70; omega,
    monoLin 1 0, fun p => by
    simp only [NumKit.E2N, List.length_append, len_encodeNat]
    have := size_mul_le p.1 p.2; omega⟩

/-- Truncated subtraction: `10 n + 40` steps, output at most `n`. -/
theorem subTB : TB NumKit.E2N encodeNat (fun p : ℕ × ℕ => p.1 - p.2) (fun n => 10 * n + 40)
    (fun n => 1 * n + 0) :=
  ⟨TMC.Sub.sub_time, monoLin 10 40, monoLin 1 0, fun p => by
    simp only [NumKit.E2N, List.length_append, len_encodeNat]
    have := size_sub_le p.1 p.2; omega⟩

/-- Comparisons: `10 n + 30` steps, one output symbol. -/
theorem ltTB : TB NumKit.E2N Computability.encodeBool (fun p : ℕ × ℕ => decide (p.1 < p.2))
    (fun n => 10 * n + 30) (fun n => 0 * n + 1) :=
  ⟨TMC.Cmp.lt_time, monoLin 10 30, monoLin 0 1, fun p => by simp [Computability.encodeBool]⟩

theorem leTB : TB NumKit.E2N Computability.encodeBool (fun p : ℕ × ℕ => decide (p.1 ≤ p.2))
    (fun n => 10 * n + 30) (fun n => 0 * n + 1) :=
  ⟨TMC.Cmp.le_time, monoLin 10 30, monoLin 0 1, fun p => by simp [Computability.encodeBool]⟩

theorem eqTB : TB NumKit.E2N Computability.encodeBool (fun p : ℕ × ℕ => decide (p.1 = p.2))
    (fun n => 10 * n + 30) (fun n => 0 * n + 1) :=
  ⟨TMC.Cmp.eq_time, monoLin 10 30, monoLin 0 1, fun p => by simp [Computability.encodeBool]⟩

end TMC.TimedNum
