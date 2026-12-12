import Mathlib

/-! Ripple-carry addition on little-endian `Nat.bits`. -/

namespace TMC.AddBits

/-- Ripple-carry addition of little-endian bit lists with carry-in `c`. -/
def addc : Bool → List Bool → List Bool → List Bool
  | c, [], [] => if c then [true] else []
  | c, x :: t, [] => (x != c) :: addc (x && c) t []
  | c, [], y :: u => (y != c) :: addc (y && c) [] u
  | c, x :: t, y :: u => (x != (y != c)) :: addc ((x && y) || (c && (x != y))) t u

theorem bits_pos (a : ℕ) (h : a ≠ 0) : Nat.bits a = (a % 2 == 1) :: Nat.bits (a / 2) := by
  have ha : a = Nat.bit (a % 2 == 1) (a / 2) := by
    rcases Nat.mod_two_eq_zero_or_one a with h2 | h2 <;> simp [Nat.bit, h2] <;> omega
  conv_lhs => rw [ha]
  rw [Nat.bits_append_bit]
  intro h0
  rcases Nat.mod_two_eq_zero_or_one a with h2 | h2 <;> simp [h2] <;> omega

/-- `Nat.bits a` as head bit and tail, valid also for `a = 0` in the form used by `addc`. -/
theorem bits_split (a : ℕ) : Nat.bits a = if a = 0 then [] else (a % 2 == 1) :: Nat.bits (a / 2) := by
  split_ifs with h
  · subst h; rfl
  · exact bits_pos a h

theorem bits0 : Nat.bits 0 = [] := rfl

/-- One step of `addc` on `Nat.bits`. -/
theorem addc_step (a b : ℕ) (c : Bool) (h : ¬ (a = 0 ∧ b = 0)) :
    addc c (Nat.bits a) (Nat.bits b) =
      ((a % 2 == 1) != ((b % 2 == 1) != c)) ::
        addc ((a % 2 == 1 && b % 2 == 1) || (c && ((a % 2 == 1) != (b % 2 == 1))))
          (Nat.bits (a / 2)) (Nat.bits (b / 2)) := by
  by_cases a0 : a = 0
  · have b0 : b ≠ 0 := by tauto
    subst a0
    rw [bits_pos b b0]
    simp only [Nat.zero_mod, Nat.zero_div, bits0, addc]
    cases c <;> cases (b % 2 == 1) <;> simp [addc]
  · by_cases b0 : b = 0
    · subst b0
      rw [bits_pos a a0]
      simp only [Nat.zero_mod, Nat.zero_div, bits0, addc]
      cases c <;> cases (a % 2 == 1) <;> simp [addc]
    · rw [bits_pos a a0, bits_pos b b0, addc]

theorem bits_add : ∀ N a b (c : Bool), a + b ≤ N →
    Nat.bits (a + b + c.toNat) = addc c (Nat.bits a) (Nat.bits b) := by
  intro N
  induction N with
  | zero =>
    intro a b c h
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    cases c <;> simp [addc]
  | succ N ih =>
    intro a b c h
    by_cases h0 : a = 0 ∧ b = 0
    · obtain ⟨rfl, rfl⟩ := h0; cases c <;> simp [addc]
    have hs : a + b + c.toNat ≠ 0 := by omega
    rw [bits_pos _ hs, addc_step a b c h0,
      ← ih (a / 2) (b / 2) _ (by omega)]
    clear ih
    congr 1
    · rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
      cases c <;> simp [ha, hb] <;> omega
    · congr 1
      rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
      cases c <;> simp [ha, hb] <;> omega

/-- Addition with no carry-in. -/
theorem bits_add' (a b : ℕ) : Nat.bits (a + b) = addc false (Nat.bits a) (Nat.bits b) := by
  simpa using bits_add (a + b) a b false le_rfl

end TMC.AddBits
