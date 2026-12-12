import PEqualNP.TMC.Signed

/-! # Integer vectors in the KANNAN encoding: projections, sums, dot products

`encV v = (List.ofFn v).flatMap I`, as in the row (`(List.ofFn p.2.2).flatMap I`).
Everything here is degree-tracked (`PB`, any `d ≥ 2`), with constants depending on the dimension only.
-/

namespace TMC.VecI
open TMC TMC.TimedNum TMC.IntKit TMC.PolyB TMC.Signed PEqualNP.CircuitLowerBounds

def encV {k : ℕ} (v : Fin k → ℤ) : List Bool := (List.ofFn v).flatMap I

theorem encV_succ {k : ℕ} (v : Fin (k + 1) → ℤ) : encV v = I (v 0) ++ encV (Fin.tail v) := by
  simp [encV, List.ofFn_succ]; rfl

theorem sgn_self (z : ℤ) : sgn (decide (0 ≤ z)) z.natAbs = z := by
  by_cases h : 0 ≤ z
  · simp [sgn, h, Int.natAbs_of_nonneg h]
  · simp [sgn, h, Int.ofNat_natAbs_of_nonpos (by omega : z ≤ 0)]

abbrev EI : ℤ × List Bool → List Bool := fun p => I p.1 ++ p.2

section
variable {d : ℕ} (hd : 2 ≤ d)
include hd

/-- First integer of `I z ++ rest`. -/
theorem headPB : PB EI I (fun p => p.1) d := by
  have h1 : 1 ≤ d := by omega
  let f := fun p : ℤ × List Bool => (bN (decide (0 ≤ p.1)), p.1.natAbs, p.2)
  have hb : PB EI encodeNat (fun p => bN (decide (0 ≤ p.1))) d :=
    PB.comp (f := f) (g := fun q => q.1) h1 (splitPB h1) (p1PB h1)
  have hm : PB EI encodeNat (fun p => p.1.natAbs) d :=
    PB.comp (f := f) (g := fun q => q.2.1) h1 (splitPB h1) (p2PB h1)
  have hF := PB.fanC h1 hb hm
  have hJ : PB EI (fun q : Bool × ℕ × List Bool => encodeNat (bN q.1) ++ encodeNat q.2.1 ++ q.2.2)
      (fun p => (decide (0 ≤ p.1), p.1.natAbs, ([] : List Bool))) d :=
    PB.retype EI _ _ id (fun _ => rfl) (fun p => by simp) hF
  refine PB.retype EI I (fun p => p.1) id (fun _ => rfl) (fun p => ?_) (PB.comp h1 hJ (joinPB h1))
  simp only [id, List.append_nil]; rw [sgn_self]

/-- The rest of `I z ++ rest`. -/
theorem restPB : PB EI (fun r : List Bool => r) (fun p => p.2) d := by
  have h1 : 1 ≤ d := by omega
  exact PB.comp (f := fun p : ℤ × List Bool => (bN (decide (0 ≤ p.1)), p.1.natAbs, p.2))
    (g := fun q => q.2.2) h1 (splitPB h1) (p3PB h1)

/-- The identity, as push 0 then drop. -/
theorem idPB : PB (fun r : List Bool => r) (fun r : List Bool => r) (fun r => r) d :=
  PB.comp (by omega) (PB.lin (by omega) (pushTB 0)) (dropPB (by omega))

/-- Drop a whole vector. -/
theorem dropVPB : ∀ k : ℕ,
    PB (fun p : (Fin k → ℤ) × List Bool => encV p.1 ++ p.2) (fun r : List Bool => r) (fun p => p.2) d
  | 0 => PB.retype _ _ _ (fun p => p.2) (fun p => by simp [encV]) (fun _ => rfl) (idPB hd)
  | k + 1 => by
    have t : PB (fun p : (Fin (k + 1) → ℤ) × List Bool => encV p.1 ++ p.2)
        (fun p : (Fin k → ℤ) × List Bool => encV p.1 ++ p.2) (fun p => (Fin.tail p.1, p.2)) d :=
      PB.retype _ _ _ (fun p => (p.1 0, encV (Fin.tail p.1) ++ p.2))
        (fun p => by simp [encV_succ]) (fun _ => rfl) (restPB hd)
    exact PB.comp (f := fun p : (Fin (k + 1) → ℤ) × List Bool => (Fin.tail p.1, p.2))
      (g := fun p : (Fin k → ℤ) × List Bool => p.2) (by omega) t (dropVPB k)

/-- Coordinate `j` of a vector followed by anything. -/
theorem projPB : ∀ (k : ℕ) (j : Fin k),
    PB (fun p : (Fin k → ℤ) × List Bool => encV p.1 ++ p.2) I (fun p => p.1 j) d
  | 0, j => j.elim0
  | k + 1, j => by
    have h1 : 1 ≤ d := by omega
    refine Fin.cases ?_ (fun j' => ?_) j
    · exact PB.retype _ I _ (fun p => (p.1 0, encV (Fin.tail p.1) ++ p.2))
        (fun p => by simp [encV_succ]) (fun _ => rfl) (headPB hd)
    · have t : PB (fun p : (Fin (k + 1) → ℤ) × List Bool => encV p.1 ++ p.2)
          (fun p : (Fin k → ℤ) × List Bool => encV p.1 ++ p.2) (fun p => (Fin.tail p.1, p.2)) d :=
        PB.retype _ _ _ (fun p => (p.1 0, encV (Fin.tail p.1) ++ p.2))
          (fun p => by simp [encV_succ]) (fun _ => rfl) (restPB hd)
      exact PB.comp h1 t (projPB k j')

/-- Combine two integer-valued machines with a signed binary operation. -/
theorem binI {α : Type} {ea : α → List Bool} {op : ℤ × ℤ → ℤ} {f g : α → ℤ}
    (hop : PB E2I I op d) (hf : PB ea I f d) (hg : PB ea I g d) :
    PB ea I (fun a => op (f a, g a)) d :=
  PB.comp (by omega) (PB.retype ea E2I (fun a => (f a, g a)) id (fun _ => rfl) (fun _ => rfl)
    (PB.fanC (by omega) hf hg)) hop

/-- A sum of `k` integer machines, for each fixed `k`. -/
theorem sumPB {α : Type} {ea : α → List Bool} (k₀ : PB ea I (fun _ => 0) d) :
    ∀ (k : ℕ) (g : Fin k → α → ℤ), (∀ j, PB ea I (g j) d) → PB ea I (fun a => ∑ j, g j a) d
  | 0, g, _ => by simpa using k₀
  | k + 1, g, hg => by
    have ih := sumPB k₀ k (fun j => g j.succ) (fun j => hg j.succ)
    have := binI hd (addIPB hd) (hg 0) ih
    simpa [Fin.sum_univ_succ] using this

/-- Any integer constant, on any input. -/
theorem constIPB {α : Type} (ea : α → List Bool) (c : ℤ) : PB ea I (fun _ => c) d :=
  diffPB (by omega) (constPB (by omega) ea c.toNat) (constPB (by omega) ea (-c).toNat)
    (fun _ => by omega)

/-- **Dot product** of two dimension-`k` vectors: `encV u ++ encV y ↦ I (∑ j, u j * y j)`. -/
theorem dotPB (k : ℕ) :
    PB (fun p : (Fin k → ℤ) × (Fin k → ℤ) => encV p.1 ++ encV p.2) I
      (fun p => ∑ j, p.1 j * p.2 j) d := by
  have h1 : 1 ≤ d := by omega
  refine sumPB hd (constIPB hd _ 0) k (fun j (p : (Fin k → ℤ) × (Fin k → ℤ)) => p.1 j * p.2 j) (fun j => binI hd (mulIPB hd) ?_ ?_)
  · exact PB.retype _ I (fun p : (Fin k → ℤ) × (Fin k → ℤ) => p.1 j)
      (fun p : (Fin k → ℤ) × (Fin k → ℤ) => (p.1, encV p.2)) (fun _ => rfl) (fun _ => rfl)
      (projPB hd k j)
  · have t : PB (fun p : (Fin k → ℤ) × (Fin k → ℤ) => encV p.1 ++ encV p.2)
        (fun p : (Fin k → ℤ) × List Bool => encV p.1 ++ p.2)
        (fun p : (Fin k → ℤ) × (Fin k → ℤ) => (p.2, ([] : List Bool))) d :=
      PB.retype _ _ _ (fun p : (Fin k → ℤ) × (Fin k → ℤ) => (p.1, encV p.2)) (fun _ => rfl)
        (fun _ => by simp) (dropVPB hd k)
    exact PB.comp h1 t (projPB hd k j)

end

end TMC.VecI
