import PEqualNP.TMC.IntKit
import PEqualNP.TMC.PolyB

/-! # Timed bundles for signed arithmetic in the KANNAN encoding

Building blocks as `TimedNum.TB` bundles (explicit time and output length):
`fstTB` (`encodeNat a ++ rest ↦ encodeNat a`), `dropTB`, `splitTB`, `joinTB`, `eraseTB`, `constTB`,
and `TB.retype` (same machine, new typed view).
-/

namespace TMC.Signed
open TMC Prog TMC.Add TMC.Pad TMC.TimedNum TMC.IntKit TMC.Fst PEqualNP.CircuitLowerBounds
open PEqualNP.Library TMC.PolyB

/-- Same machine, new typed view. -/
theorem TB.retype {α α' β β' : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    {T L : ℕ → ℕ} (ea' : α' → List Bool) (eb' : β' → List Bool) (f' : α' → β') (φ : α' → α)
    (hin : ∀ x, ea' x = ea (φ x)) (hout : ∀ x, eb' (f' x) = eb (f (φ x)))
    (h : TB ea eb f T L) : TB ea' eb' f' T L := by
  obtain ⟨⟨c, hc⟩, mT, mL, hl⟩ := h
  refine ⟨⟨⟨c.toTM2ComputableAux, c.time, fun x => ?_⟩, hc⟩, mT, mL, ?_⟩
  · rw [hin, hout]; exact c.outputsFun (φ x)
  · intro x; rw [hin, hout]; exact hl (φ x)

theorem monoL (c d : ℕ) : Monotone (fun n : ℕ => c * n + d) := monoLin c d

/-- First number of a calculator stack, in `2 n + 10` steps. -/
theorem fstTB : TB (fun p : ℕ × List Bool => encodeNat p.1 ++ p.2) encodeNat (fun p => p.1)
    (fun n => 2 * n + 10) (fun n => 1 * n + 0) := by
  refine ⟨?_, monoL 2 10, monoL 1 0, fun p => by simp⟩
  refine computableInTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ fstP 0 1 none
    (Equiv.refl _) (Equiv.refl _) (fun n => 2 * n + 10) (fun p => ?_)
  simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1]
  have e1 : encodeNat p.1 ++ p.2 = pairs p.1.bits ++ false :: p.2 := by simp [encodeNat, pairs]
  have e2 : encodeNat p.1 = pairs p.1.bits ++ [false] := by simp [encodeNat, pairs]
  rw [e1, e2]
  refine ⟨_, ?_, fstP_run p.1.bits p.2⟩
  have : (pairs p.1.bits).length = 2 * p.1.bits.length := length_pairs _
  simp [this]; omega

/-- Drop the first number, in `10 n + 20` steps. -/
theorem dropTB : TB (fun p : ℕ × List Bool => encodeNat p.1 ++ p.2) (fun r : List Bool => r)
    (fun p => p.2) (fun n => 10 * n + 20) (fun n => 1 * n + 0) :=
  ⟨TMC.Stack.dropR_time, monoL 10 20, monoL 1 0, fun p => by simp⟩

/-- Sign split as a bundle. -/
theorem splitTB : TB (fun p : ℤ × List Bool => I p.1 ++ p.2)
    (fun q : ℕ × ℕ × List Bool => encodeNat q.1 ++ encodeNat q.2.1 ++ q.2.2)
    (fun p => (bN (decide (0 ≤ p.1)), p.1.natAbs, p.2)) (fun n => 4 * n + 14) (fun n => 1 * n + 2) := by
  refine ⟨sgnSplit_time, monoL 4 14, monoL 1 2, fun p => ?_⟩
  rw [enc_bN]
  have : (pairs p.1.natAbs.bits).length = 2 * p.1.natAbs.bits.length := length_pairs _
  simp only [I_eq, encodeNat, List.length_append, List.length_cons, this]
  split <;> simp <;> omega

/-- Sign join as a bundle. -/
theorem joinTB : TB (fun q : Bool × ℕ × List Bool => encodeNat (bN q.1) ++ encodeNat q.2.1 ++ q.2.2)
    (fun p : ℤ × List Bool => I p.1 ++ p.2) (fun q => (sgn q.1 q.2.1, q.2.2))
    (fun n => 4 * n + 14) (fun n => 1 * n + 2) := by
  refine ⟨sgnJoin_time, monoL 4 14, monoL 1 2, fun q => ?_⟩
  rw [enc_bN]
  have : (pairs q.2.1.bits).length = 2 * q.2.1.bits.length := length_pairs _
  simp only [I_eq, natAbs_sgn, encodeNat, List.length_append, List.length_cons, this]
  split <;> simp <;> omega

/-- Erase the input, in `4 n + 4` steps. -/
theorem eraseTB {α : Type} (ea : α → List Bool) :
    TB ea (fun r : List Bool => r) (fun _ => []) (fun n => 4 * n + 4) (fun n => 0 * n + 0) := by
  refine ⟨PEqualNP.Library.Evasion.tp_time _ _ _ (fun _ => none) (fun _ => none) true ?_,
    monoL 4 4, monoL 0 0, fun _ => by simp⟩
  intro a
  have hn : ∀ l : List Bool, l.filterMap (fun _ => (none : Option Bool)) = [] := by
    intro l; induction l <;> simp_all
  simp [hn]

/-- Push a constant onto a calculator stack. -/
theorem pushTB (k : ℕ) : TB (fun r : List Bool => r) (fun q : ℕ × List Bool => encodeNat q.1 ++ q.2)
    (fun r => (k, r)) (fun n => 10 * n + 10) (fun n => 1 * n + (encodeNat k).length) :=
  ⟨TMC.Stack.pushR_time k, monoL 10 10, monoL 1 _, fun r => by simp; omega⟩

/-- A constant, on any input. -/
theorem constTB {α : Type} (ea : α → List Bool) (k : ℕ) :
    TB ea encodeNat (fun _ => k)
      (fun n => (4 * n + 4) + (2 * (0 * n + 0) + 2) + (10 * (0 * n + 0) + 10))
      (fun n => 1 * (0 * n + 0) + (encodeNat k).length) :=
  TB.retype ea encodeNat (fun _ => k) id (fun _ => rfl) (fun _ => by simp)
    (comp (eraseTB ea) (pushTB k))

/-! ## Degree-tracked versions (every degree `d ≥ 1`) -/

section
variable {d : ℕ} (hd : 1 ≤ d)
include hd

theorem fstPB : PB (fun p : ℕ × List Bool => encodeNat p.1 ++ p.2) encodeNat (fun p => p.1) d :=
  PB.lin hd fstTB
theorem dropPB : PB (fun p : ℕ × List Bool => encodeNat p.1 ++ p.2) (fun r : List Bool => r)
    (fun p => p.2) d := PB.lin hd dropTB
theorem splitPB : PB (fun p : ℤ × List Bool => I p.1 ++ p.2)
    (fun q : ℕ × ℕ × List Bool => encodeNat q.1 ++ encodeNat q.2.1 ++ q.2.2)
    (fun p => (bN (decide (0 ≤ p.1)), p.1.natAbs, p.2)) d := PB.lin hd splitTB
theorem joinPB : PB (fun q : Bool × ℕ × List Bool => encodeNat (bN q.1) ++ encodeNat q.2.1 ++ q.2.2)
    (fun p : ℤ × List Bool => I p.1 ++ p.2) (fun q => (sgn q.1 q.2.1, q.2.2)) d := PB.lin hd joinTB

theorem constPB {α : Type} (ea : α → List Bool) (k : ℕ) : PB ea encodeNat (fun _ => k) d := by
  refine PB.of (constTB ea k) (c := 16 + (encodeNat k).length) (fun n => ?_) (fun n => ?_)
  · have := le_pow n d hd; nlinarith
  · nlinarith

/-! ### Projections from a calculator stack `encodeNat a ++ encodeNat b ++ rest` -/

abbrev E3 : ℕ × ℕ × List Bool → List Bool := fun q => encodeNat q.1 ++ encodeNat q.2.1 ++ q.2.2

theorem p1PB : PB E3 encodeNat (fun q => q.1) d :=
  PB.retype E3 encodeNat (fun q => q.1) (fun q => (q.1, encodeNat q.2.1 ++ q.2.2))
    (fun q => by simp [E3]) (fun _ => rfl) (fstPB hd)

theorem tailPB : PB E3 (fun p : ℕ × List Bool => encodeNat p.1 ++ p.2) (fun q => q.2) d :=
  PB.retype E3 _ (fun q => q.2) (fun q => (q.1, encodeNat q.2.1 ++ q.2.2))
    (fun q => by simp [E3]) (fun _ => rfl) (dropPB hd)

theorem p2PB : PB E3 encodeNat (fun q => q.2.1) d := PB.comp hd (tailPB hd) (fstPB hd)
theorem p3PB : PB E3 (fun r : List Bool => r) (fun q => q.2.2) d := PB.comp hd (tailPB hd) (dropPB hd)

/-! ### Two signed integers `I z₁ ++ I z₂` -/

abbrev E2I : ℤ × ℤ → List Bool := fun p => I p.1 ++ I p.2

theorem s1PB : PB E2I E3 (fun p => (bN (decide (0 ≤ p.1)), p.1.natAbs, I p.2)) d :=
  PB.retype E2I E3 _ (fun p => (p.1, I p.2)) (fun _ => rfl) (fun _ => rfl) (splitPB hd)

theorem s2PB : PB E2I E3 (fun p => (bN (decide (0 ≤ p.2)), p.2.natAbs, ([] : List Bool))) d := by
  have r : PB E2I (fun q : ℤ × List Bool => I q.1 ++ q.2) (fun p => (p.2, ([] : List Bool))) d :=
    PB.retype E2I _ (fun p => (p.2, ([] : List Bool))) id (fun _ => rfl) (fun _ => by simp)
      (PB.comp hd (s1PB hd) (p3PB hd))
  exact PB.comp hd r (splitPB hd)

/-- The four numbers `bN s₁, |z₁|, bN s₂, |z₂|` as machines on `I z₁ ++ I z₂`. -/
theorem b1PB : PB E2I encodeNat (fun p : ℤ × ℤ => bN (decide (0 ≤ p.1))) d :=
  PB.comp (f := fun p : ℤ × ℤ => (bN (decide (0 ≤ p.1)), p.1.natAbs, I p.2)) (g := fun q => q.1)
    hd (s1PB hd) (p1PB hd)
theorem m1PB : PB E2I encodeNat (fun p : ℤ × ℤ => p.1.natAbs) d :=
  PB.comp (f := fun p : ℤ × ℤ => (bN (decide (0 ≤ p.1)), p.1.natAbs, I p.2)) (g := fun q => q.2.1)
    hd (s1PB hd) (p2PB hd)
theorem b2PB : PB E2I encodeNat (fun p : ℤ × ℤ => bN (decide (0 ≤ p.2))) d :=
  PB.comp (f := fun p : ℤ × ℤ => (bN (decide (0 ≤ p.2)), p.2.natAbs, ([] : List Bool)))
    (g := fun q => q.1) hd (s2PB hd) (p1PB hd)
theorem m2PB : PB E2I encodeNat (fun p : ℤ × ℤ => p.2.natAbs) d :=
  PB.comp (f := fun p : ℤ × ℤ => (bN (decide (0 ≤ p.2)), p.2.natAbs, ([] : List Bool)))
    (g := fun q => q.2.1) hd (s2PB hd) (p2PB hd)

end

/-! ## Signed addition -/

/-- Positive and negative parts from sign and magnitude. -/
def Pp (b m : ℕ) : ℕ := b * m
def Nn (b m : ℕ) : ℕ := m - b * m

/-- Sign number and magnitude of `P - N`. -/
def sNum (P N : ℕ) : ℕ := 1 - ((N - P) - (N - P - 1))
def mag (P N : ℕ) : ℕ := (P - N) + (N - P)

theorem sNum_le (P N : ℕ) : sNum P N ≤ 1 := by unfold sNum; omega

theorem bN_dec (x : ℕ) (h : x ≤ 1) : bN (decide (x = 1)) = x := by
  unfold bN; split <;> simp_all <;> omega

theorem pn_val (z : ℤ) :
    (Pp (bN (decide (0 ≤ z))) z.natAbs : ℤ) - Nn (bN (decide (0 ≤ z))) z.natAbs = z := by
  unfold Pp Nn bN
  by_cases h : 0 ≤ z
  · simp [h]
  · have hz : (z.natAbs : ℤ) = -z := by omega
    simp [h, hz]

theorem sgn_pn (P N : ℕ) : sgn (decide (sNum P N = 1)) (mag P N) = (P : ℤ) - N := by
  unfold sgn sNum mag
  by_cases h : N ≤ P
  · have : 1 - (N - P - (N - P - 1)) = 1 := by omega
    simp [this]; omega
  · have : 1 - (N - P - (N - P - 1)) = 0 := by omega
    simp [this]; omega

theorem add_identity (z₁ z₂ : ℤ) :
    let b₁ := bN (decide (0 ≤ z₁)); let b₂ := bN (decide (0 ≤ z₂))
    let P := Pp b₁ z₁.natAbs + Pp b₂ z₂.natAbs
    let N := Nn b₁ z₁.natAbs + Nn b₂ z₂.natAbs
    sgn (decide (sNum P N = 1)) (mag P N) = z₁ + z₂ := by
  intro b₁ b₂ P N
  rw [sgn_pn]
  have h1 := pn_val z₁; have h2 := pn_val z₂
  simp only [P, N, b₁, b₂, Nat.cast_add]
  omega

/-- **Signed addition** in the KANNAN encoding: `I z₁ ++ I z₂ ↦ I (z₁ + z₂)`, any degree `d ≥ 2`. -/
theorem addIPB {d : ℕ} (hd : 2 ≤ d) : PB E2I I (fun p : ℤ × ℤ => p.1 + p.2) d := by
  have h1 : 1 ≤ d := by omega
  let b₁ := fun p : ℤ × ℤ => bN (decide (0 ≤ p.1))
  let b₂ := fun p : ℤ × ℤ => bN (decide (0 ≤ p.2))
  let m₁ := fun p : ℤ × ℤ => p.1.natAbs
  let m₂ := fun p : ℤ × ℤ => p.2.natAbs
  have P₁ : PB E2I encodeNat (fun p => Pp (b₁ p) (m₁ p)) d := PB.bin h1 (mulPB hd) (b1PB h1) (m1PB h1)
  have P₂ : PB E2I encodeNat (fun p => Pp (b₂ p) (m₂ p)) d := PB.bin h1 (mulPB hd) (b2PB h1) (m2PB h1)
  have N₁ : PB E2I encodeNat (fun p => Nn (b₁ p) (m₁ p)) d := PB.bin h1 (subPB h1) (m1PB h1) P₁
  have N₂ : PB E2I encodeNat (fun p => Nn (b₂ p) (m₂ p)) d := PB.bin h1 (subPB h1) (m2PB h1) P₂
  let P := fun p => Pp (b₁ p) (m₁ p) + Pp (b₂ p) (m₂ p)
  let N := fun p => Nn (b₁ p) (m₁ p) + Nn (b₂ p) (m₂ p)
  have hP : PB E2I encodeNat P d := PB.bin h1 (addPB h1) P₁ P₂
  have hN : PB E2I encodeNat N d := PB.bin h1 (addPB h1) N₁ N₂
  have hNP : PB E2I encodeNat (fun p => N p - P p) d := PB.bin h1 (subPB h1) hN hP
  have hPN : PB E2I encodeNat (fun p => P p - N p) d := PB.bin h1 (subPB h1) hP hN
  have hNP1 : PB E2I encodeNat (fun p => N p - P p - 1) d :=
    PB.bin h1 (subPB h1) hNP (constPB h1 E2I 1)
  have hD : PB E2I encodeNat (fun p => (N p - P p) - (N p - P p - 1)) d :=
    PB.bin h1 (subPB h1) hNP hNP1
  have hS : PB E2I encodeNat (fun p => sNum (P p) (N p)) d :=
    PB.bin h1 (subPB h1) (constPB h1 E2I 1) hD
  have hM : PB E2I encodeNat (fun p => mag (P p) (N p)) d := PB.bin h1 (addPB h1) hPN hNP
  have hF := PB.fanC h1 hS hM
  have hJ : PB E2I (fun q : Bool × ℕ × List Bool => encodeNat (bN q.1) ++ encodeNat q.2.1 ++ q.2.2)
      (fun p => (decide (sNum (P p) (N p) = 1), mag (P p) (N p), ([] : List Bool))) d :=
    PB.retype E2I _ _ id (fun _ => rfl) (fun p => by simp [bN_dec _ (sNum_le _ _)]) hF
  have hR := PB.comp h1 hJ (joinPB h1)
  refine PB.retype E2I I (fun p : ℤ × ℤ => p.1 + p.2) id (fun _ => rfl) (fun p => ?_) hR
  simp only [id, List.append_nil]
  congr 1
  exact (add_identity p.1 p.2).symm

/-- Any `P - N` with `P`, `N` degree-`d` machines is a degree-`d` machine into `I`. -/
theorem diffPB {α : Type} {ea : α → List Bool} {d : ℕ} (h1 : 1 ≤ d) {P N : α → ℕ} {z : α → ℤ}
    (hP : PB ea encodeNat P d) (hN : PB ea encodeNat N d) (hz : ∀ a, z a = (P a : ℤ) - N a) :
    PB ea I z d := by
  have hNP : PB ea encodeNat (fun p => N p - P p) d := PB.bin h1 (subPB h1) hN hP
  have hPN : PB ea encodeNat (fun p => P p - N p) d := PB.bin h1 (subPB h1) hP hN
  have hNP1 : PB ea encodeNat (fun p => N p - P p - 1) d :=
    PB.bin h1 (subPB h1) hNP (constPB h1 ea 1)
  have hD : PB ea encodeNat (fun p => (N p - P p) - (N p - P p - 1)) d :=
    PB.bin h1 (subPB h1) hNP hNP1
  have hS : PB ea encodeNat (fun p => sNum (P p) (N p)) d :=
    PB.bin h1 (subPB h1) (constPB h1 ea 1) hD
  have hM : PB ea encodeNat (fun p => mag (P p) (N p)) d := PB.bin h1 (addPB h1) hPN hNP
  have hF := PB.fanC h1 hS hM
  have hJ : PB ea (fun q : Bool × ℕ × List Bool => encodeNat (bN q.1) ++ encodeNat q.2.1 ++ q.2.2)
      (fun p => (decide (sNum (P p) (N p) = 1), mag (P p) (N p), ([] : List Bool))) d :=
    PB.retype ea _ _ id (fun _ => rfl) (fun p => by simp [bN_dec _ (sNum_le _ _)]) hF
  have hR := PB.comp h1 hJ (joinPB h1)
  refine PB.retype ea I z id (fun _ => rfl) (fun p => ?_) hR
  simp only [id, List.append_nil]
  rw [sgn_pn, hz]

section mulsec
variable {d : ℕ} (hd : 2 ≤ d)
include hd

theorem P1PB : PB E2I encodeNat (fun p : ℤ × ℤ => Pp (bN (decide (0 ≤ p.1))) p.1.natAbs) d :=
  PB.bin (by omega) (mulPB hd) (b1PB (by omega)) (m1PB (by omega))
theorem P2PB : PB E2I encodeNat (fun p : ℤ × ℤ => Pp (bN (decide (0 ≤ p.2))) p.2.natAbs) d :=
  PB.bin (by omega) (mulPB hd) (b2PB (by omega)) (m2PB (by omega))
theorem N1PB : PB E2I encodeNat (fun p : ℤ × ℤ => Nn (bN (decide (0 ≤ p.1))) p.1.natAbs) d :=
  PB.bin (by omega) (subPB (by omega)) (m1PB (by omega)) (P1PB hd)
theorem N2PB : PB E2I encodeNat (fun p : ℤ × ℤ => Nn (bN (decide (0 ≤ p.2))) p.2.natAbs) d :=
  PB.bin (by omega) (subPB (by omega)) (m2PB (by omega)) (P2PB hd)

/-- **Signed multiplication**: `I z₁ ++ I z₂ ↦ I (z₁ * z₂)`, any degree `d ≥ 2`. -/
theorem mulIPB : PB E2I I (fun p : ℤ × ℤ => p.1 * p.2) d := by
  have h1 : 1 ≤ d := by omega
  have hP := PB.bin h1 (addPB h1) (PB.bin h1 (mulPB hd) (P1PB hd) (P2PB hd))
    (PB.bin h1 (mulPB hd) (N1PB hd) (N2PB hd))
  have hN := PB.bin h1 (addPB h1) (PB.bin h1 (mulPB hd) (P1PB hd) (N2PB hd))
    (PB.bin h1 (mulPB hd) (N1PB hd) (P2PB hd))
  refine diffPB h1 hP hN (fun p => ?_)
  have a := pn_val p.1; have b := pn_val p.2
  push_cast
  generalize (Pp (bN (decide (0 ≤ p.1))) p.1.natAbs : ℤ) = x₁ at a ⊢
  generalize (Nn (bN (decide (0 ≤ p.1))) p.1.natAbs : ℤ) = y₁ at a ⊢
  generalize (Pp (bN (decide (0 ≤ p.2))) p.2.natAbs : ℤ) = x₂ at b ⊢
  generalize (Nn (bN (decide (0 ≤ p.2))) p.2.natAbs : ℤ) = y₂ at b ⊢
  rw [← a, ← b]; ring

/-- **Signed subtraction**: `I z₁ ++ I z₂ ↦ I (z₁ - z₂)`. -/
theorem subIPB : PB E2I I (fun p : ℤ × ℤ => p.1 - p.2) d := by
  have h1 : 1 ≤ d := by omega
  refine diffPB h1 (PB.bin h1 (addPB h1) (P1PB hd) (N2PB hd))
    (PB.bin h1 (addPB h1) (N1PB hd) (P2PB hd)) (fun p => ?_)
  have a := pn_val p.1; have b := pn_val p.2
  push_cast; omega

/-- **Signed comparison** `z₁ ≤ z₂`, as a Boolean. -/
theorem leIPB : PB E2I Computability.encodeBool (fun p : ℤ × ℤ => decide (p.1 ≤ p.2)) d := by
  have h1 : 1 ≤ d := by omega
  have h := PB.bin h1 (lePB h1) (PB.bin h1 (addPB h1) (P1PB hd) (N2PB hd))
    (PB.bin h1 (addPB h1) (N1PB hd) (P2PB hd))
  refine PB.retype E2I _ _ id (fun _ => rfl) (fun p => ?_) h
  have a := pn_val p.1; have b := pn_val p.2
  simp only [id]; congr 1; apply decide_eq_decide.2; omega

end mulsec

end TMC.Signed
