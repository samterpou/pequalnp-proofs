import PEqualNP.TMC.TimedNum

/-! # Degree-tracked machines

`PB ea eb f d`: for some constant `c`, `f` runs within `c (n+1)^d` steps and its output has length at
most `c (n+1)` (linear output). Composition, concatenated fan-out and binary operations keep the
degree `d` (for `1 ≤ d`); only the constant grows. This is the shape a row such as KANNAN-ILP
(2b49f8e69cde) asks for: a degree uniform in the dimension, a constant that may depend on it.
-/

namespace TMC.PolyB
open TMC.Timed TMC.TimedNum PEqualNP.Library PEqualNP.CircuitLowerBounds

def PB {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (f : α → β) (d : ℕ) : Prop :=
  ∃ c T L, TB ea eb f T L ∧ ∀ n, T n ≤ c * (n + 1) ^ d ∧ L n ≤ c * (n + 1)

theorem lin_pow (a b n d : ℕ) : (a * (n + 1) + b) ^ d ≤ (a + b) ^ d * (n + 1) ^ d := by
  rw [← mul_pow]; apply Nat.pow_le_pow_left; nlinarith

theorem le_pow (n d : ℕ) (hd : 1 ≤ d) : n + 1 ≤ (n + 1) ^ d := by
  calc n + 1 = (n + 1) ^ 1 := (pow_one _).symm
    _ ≤ (n + 1) ^ d := Nat.pow_le_pow_right (by omega) hd

theorem PB.of {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β} {d c : ℕ}
    {T L : ℕ → ℕ} (h : TB ea eb f T L) (hT : ∀ n, T n ≤ c * (n + 1) ^ d)
    (hL : ∀ n, L n ≤ c * (n + 1)) : PB ea eb f d := ⟨c, T, L, h, fun n => ⟨hT n, hL n⟩⟩

theorem PB.retype {α α' β β' : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β} {d : ℕ}
    (ea' : α' → List Bool) (eb' : β' → List Bool) (f' : α' → β') (φ : α' → α)
    (hin : ∀ x, ea' x = ea (φ x)) (hout : ∀ x, eb' (f' x) = eb (f (φ x)))
    (h : PB ea eb f d) : PB ea' eb' f' d := by
  obtain ⟨c, T, L, ⟨⟨m, hm⟩, mT, mL, hl⟩, hb⟩ := h
  refine ⟨c, T, L, ⟨⟨⟨m.toTM2ComputableAux, m.time, fun x => ?_⟩, hm⟩, mT, mL, ?_⟩, hb⟩
  · rw [hin, hout]; exact m.outputsFun (φ x)
  · intro x; rw [hin, hout]; exact hl (φ x)

theorem PB.comp {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} {d : ℕ} (hd : 1 ≤ d)
    (h1 : PB ea eb f d) (h2 : PB eb ec g d) : PB ea ec (fun a => g (f a)) d := by
  obtain ⟨c1, T1, L1, t1, b1⟩ := h1
  obtain ⟨c2, T2, L2, t2, b2⟩ := h2
  refine PB.of (TimedNum.comp t1 t2) (c := c1 + 2 * c1 + 2 + c2 * (c1 + 1) ^ d + c2 * (c1 + 1))
    (fun n => ?_) (fun n => ?_)
  · have e1 := (b1 n).1; have e2 := (b1 n).2
    have e3 := (b2 (L1 n)).1
    have e4 : (L1 n + 1) ^ d ≤ (c1 + 1) ^ d * (n + 1) ^ d :=
      (Nat.pow_le_pow_left (by omega) d).trans (lin_pow c1 1 n d)
    have e5 := le_pow n d hd
    have e6 : c2 * (L1 n + 1) ^ d ≤ c2 * (c1 + 1) ^ d * (n + 1) ^ d := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ e4
    have e7 : 2 * L1 n + 2 ≤ (2 * c1 + 2) * (n + 1) ^ d := by nlinarith
    nlinarith
  · have e2 := (b1 n).2
    have e3 := (b2 (L1 n)).2
    have e4 : c2 * (L1 n + 1) ≤ c2 * (c1 + 1) * (n + 1) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ (by nlinarith)
    have e5 : c2 * (c1 + 1) * (n + 1) ≤
        (c1 + 2 * c1 + 2 + c2 * (c1 + 1) ^ d + c2 * (c1 + 1)) * (n + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega

theorem PB.fanC {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : α → γ} {d : ℕ} (hd : 1 ≤ d)
    (hf : PB ea eb f d) (hg : PB ea ec g d) :
    PB ea (fun q : β × γ => eb q.1 ++ ec q.2) (fun a => (f a, g a)) d := by
  obtain ⟨cf, Tf, Lf, tf, bf⟩ := hf
  obtain ⟨cg, Tg, Lg, tg, bg⟩ := hg
  let K := 2 + 2 * cf + cg * (3 + 2 * cf)
  refine PB.of (TimedNum.fanC tf tg)
    (c := cf * (K + 1) ^ d + cg * (K + 1) ^ d + 40 * (K + 1) + 6 * (cf + cg) + 6 + cf + cg)
    (fun n => ?_) (fun n => ?_)
  · -- bound the intermediate size B
    have l1 : Lf (2 * n) ≤ 2 * cf * (n + 1) := by have := (bf (2 * n)).2; nlinarith
    have l2 : Lg (2 * n + Lf (2 * n)) ≤ cg * (3 + 2 * cf) * (n + 1) := by
      have := (bg (2 * n + Lf (2 * n))).2
      have : cg * (2 * n + Lf (2 * n) + 1) ≤ cg * ((3 + 2 * cf) * (n + 1)) :=
        Nat.mul_le_mul_left _ (by nlinarith)
      nlinarith
    set B := 2 * n + Lf (2 * n) + Lg (2 * n + Lf (2 * n)) with hB
    have hB1 : B + 1 ≤ (K + 1) * (n + 1) := by simp only [K]; nlinarith
    have pB : (B + 1) ^ d ≤ (K + 1) ^ d * (n + 1) ^ d := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left hB1 d
    have tf1 : Tf B ≤ cf * (K + 1) ^ d * (n + 1) ^ d := by
      have := (bf B).1; rw [mul_assoc]; exact this.trans (Nat.mul_le_mul_left _ pB)
    have tg1 : Tg B ≤ cg * (K + 1) ^ d * (n + 1) ^ d := by
      have := (bg B).1; rw [mul_assoc]; exact this.trans (Nat.mul_le_mul_left _ pB)
    have e5 := le_pow n d hd
    have lf1 := (bf n).2
    have lg1 := (bg n).2
    have hlin : 40 * B + 40 + 6 * (Lf n + Lg n) + 6 ≤
        (40 * (K + 1) + 6 * (cf + cg) + 6) * (n + 1) := by nlinarith
    have hlin2 : (40 * (K + 1) + 6 * (cf + cg) + 6) * (n + 1) ≤
        (40 * (K + 1) + 6 * (cf + cg) + 6) * (n + 1) ^ d := Nat.mul_le_mul_left _ e5
    simp only [fanT]
    nlinarith
  · have h1 := (bf n).2; have h2 := (bg n).2
    have : (cf + cg) * (n + 1) ≤ (cf * (K + 1) ^ d + cg * (K + 1) ^ d + 40 * (K + 1) +
        6 * (cf + cg) + 6 + cf + cg) * (n + 1) := Nat.mul_le_mul_right _ (by omega)
    nlinarith

theorem PB.bin {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {op : ℕ × ℕ → β}
    {f g : α → ℕ} {d : ℕ} (hd : 1 ≤ d)
    (hop : PB NumKit.E2N eb op d) (hf : PB ea encodeNat f d) (hg : PB ea encodeNat g d) :
    PB ea eb (fun a => op (f a, g a)) d :=
  PB.comp hd (PB.fanC hd hf hg) hop

/-- A linear-time bundle has every degree `d ≥ 1`. -/
theorem PB.lin {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β} {d a b e g : ℕ}
    (hd : 1 ≤ d) (h : TB ea eb f (fun n => a * n + b) (fun n => e * n + g)) : PB ea eb f d := by
  refine PB.of h (c := a + b + e + g) (fun n => ?_) (fun n => ?_)
  · have := le_pow n d hd
    have : a * n + b ≤ (a + b + e + g) * (n + 1) := by nlinarith
    nlinarith
  · nlinarith

/-- A quadratic-time bundle with linear output has every degree `d ≥ 2`. -/
theorem PB.quad {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    {d a b c e g : ℕ} (hd : 2 ≤ d)
    (h : TB ea eb f (fun n => a * n ^ 2 + b * n + c) (fun n => e * n + g)) : PB ea eb f d := by
  refine PB.of h (c := a + b + c + e + g) (fun n => ?_) (fun n => ?_)
  · have h2 : (n + 1) ^ 2 ≤ (n + 1) ^ d := Nat.pow_le_pow_right (by omega) hd
    have : a * n ^ 2 + b * n + c ≤ (a + b + c + e + g) * (n + 1) ^ 2 := by nlinarith
    nlinarith
  · nlinarith

theorem addPB {d : ℕ} (hd : 1 ≤ d) : PB NumKit.E2N encodeNat (fun p : ℕ × ℕ => p.1 + p.2) d :=
  PB.lin hd addTB
theorem subPB {d : ℕ} (hd : 1 ≤ d) : PB NumKit.E2N encodeNat (fun p : ℕ × ℕ => p.1 - p.2) d :=
  PB.lin hd subTB
theorem mulPB {d : ℕ} (hd : 2 ≤ d) : PB NumKit.E2N encodeNat (fun p : ℕ × ℕ => p.1 * p.2) d :=
  PB.quad hd mulTB
theorem ltPB {d : ℕ} (hd : 1 ≤ d) :
    PB NumKit.E2N Computability.encodeBool (fun p : ℕ × ℕ => decide (p.1 < p.2)) d := PB.lin hd ltTB
theorem lePB {d : ℕ} (hd : 1 ≤ d) :
    PB NumKit.E2N Computability.encodeBool (fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) d := PB.lin hd leTB
theorem eqPB {d : ℕ} (hd : 1 ≤ d) :
    PB NumKit.E2N Computability.encodeBool (fun p : ℕ × ℕ => decide (p.1 = p.2)) d := PB.lin hd eqTB

end TMC.PolyB
