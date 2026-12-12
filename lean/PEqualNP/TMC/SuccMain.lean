import PEqualNP.TMC.SuccM

/-! # Succinct tableau (row 4c13797fdedc): the main theorem -/

namespace TMC.SuccMain
open TMC.Succ TMC.SuccM TMC.Pad

theorem main : ∀ L : Language Bool, (∃ (k q g c : ℕ) (δ : Fin (q + 2) → (Fin k → Fin (g + 3)) → Fin (q + 2) × (Fin k → Fin (g + 3))) (P Q : ℕ × ℕ × ℕ → ℕ), let E := fun p : ℕ × ℕ × ℕ => List.replicate p.1 true ++ false :: List.replicate p.2.1 true ++ false :: Nat.bits p.2.2; PEqualNP.Library.ComputableInPolyTime E Nat.bits P ∧ PEqualNP.Library.ComputableInPolyTime E Nat.bits Q ∧ (∀ j n t, let v := Q (j, n, t); v ≤ t ∧ (∀ s, v ≤ s → s < t → P (j, n, s) ≠ P (j, n, t)) ∧ (v = 0 ∨ P (j, n, v - 1) = P (j, n, t))) ∧ ∀ x : List Bool, let n := x.length; x ∈ L ↔ ∃ w : List Bool, w.length = 2 ^ n ∧ ∃ (st : ℕ → Fin (q + 2)) (wr : Fin k → ℕ → Fin (g + 3)), st 0 = 0 ∧ st (2 ^ n * (n + 1) ^ c + c) = 1 ∧ ∀ t < 2 ^ n * (n + 1) ^ c + c, let o := δ (st t) (fun j => if Q (j, n, t) = 0 then (if j.val = 0 ∧ P (j, n, t) < n + 2 ^ n then (if (x ++ w).getD (P (j, n, t)) false then 2 else 1) else 0) else wr j (Q (j, n, t) - 1)); st (t + 1) = o.1 ∧ ∀ j, wr j t = o.2 j) → let ν : List Bool → ℕ := fun l => l.foldr (fun bit acc => 2 * acc + if bit = true then 1 else 0) 0; ∃ (c₀ a : ℕ) (idx : ℕ → List Bool × List Bool → List Bool) (chk : List Bool × List Bool → Bool), (∀ l < a, PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair (fun y : List Bool => y) (idx l)) ∧ PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair Computability.encodeBool chk ∧ (∀ x i : List Bool, i.length = x.length + c₀ * (Nat.log 2 (x.length + 2) + 1) → ∀ l < a, (idx l (x, i)).length = x.length + c₀ * (Nat.log 2 (x.length + 2) + 1)) ∧ ∀ x : List Bool, x ∈ L ↔ ∃ tab : List Bool, tab.length = 2 ^ (x.length + c₀ * (Nat.log 2 (x.length + 2) + 1)) ∧ ∀ i : List Bool, i.length = x.length + c₀ * (Nat.log 2 (x.length + 2) + 1) → chk (x, (List.range a).map (fun l => tab.getD (ν (idx l (x, i))) false) ++ i) = true := by
  intro L hL
  obtain ⟨k, q, g, c, δ, P, Q, hP, hQ, hQp, hL⟩ := hL
  set B := q + 2 + k * (g + 3) with hB
  refine ⟨2 * c + B + 1, aR k q g, fun l p => padTo p.2 (Nat.bits (addr k q g P Q l p.1.length (nu p.2))),
    chkM k q g c δ P Q, fun l _ => idxE k q g hP hQ l, ?_, ?_, ?_⟩
  · have h := TMC.Pipeline.comp TMC.Atoms.toEB (chkE k q g c δ hP hQ); exact h
  · intro x i hi l _
    simp [length_padTo, hi]
  · intro x
    have hN := room c B (by omega) x.length
    have hQx : ∀ (j : ℕ) t, Q (j, x.length, t) ≤ t := fun j t => (hQp j x.length t).1
    have hx : x ∈ L ↔ ∃ w : List Bool, w.length = 2 ^ x.length ∧ ∃ st wr, RunP k q g c δ P Q x w st wr := hL x
    rw [hx]
    constructor
    · rintro ⟨w, hw, st, wr, hrun⟩
      refine ⟨(List.range (2 ^ (x.length + (2 * c + B + 1) * (Nat.log 2 (x.length + 2) + 1)))).map
        (cell k q g w st wr x.length), by simp, fun i hi => ?_⟩
      have h := fwd k q g c δ P Q x w hw st wr hrun hQx i (by rw [hi]; exact hN)
      rw [hi] at h
      exact h
    · rintro ⟨tab, htab, hchk⟩
      exact bwd k q g c δ P Q x tab _ htab hN hQx hchk

end TMC.SuccMain

#print axioms TMC.SuccMain.main
