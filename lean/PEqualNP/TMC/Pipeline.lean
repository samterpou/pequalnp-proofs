import PEqualNP.TMC.Stack
import PEqualNP.Library.Machines.ComposeRun

/-! Chaining calculator operations: re-typing (same machine, new typed view) and composition. -/

namespace TMC.Pipeline
open PEqualNP.CircuitLowerBounds

/-- Re-typing: a machine computing `f` w.r.t. `ea, eb` also computes `f'` w.r.t. `ea', eb'`
whenever the strings agree. -/
theorem retype {α α' β β' αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (ea' : α' → List αΓ) (eb' : β' → List βΓ) (f' : α' → β') (φ : α' → α)
    (hin : ∀ x, ea' x = ea (φ x)) (hout : ∀ x, eb' (f' x) = eb (f (φ x)))
    (h : PEqualNP.Library.ComputableInPolyTime ea eb f) :
    PEqualNP.Library.ComputableInPolyTime ea' eb' f' := by
  obtain ⟨c⟩ := h
  exact ⟨{ toTM2ComputableAux := c.toTM2ComputableAux, time := c.time,
           outputsFun := fun x => by rw [hin, hout]; exact c.outputsFun (φ x) }⟩

theorem comp {α β γ αΓ βΓ γΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {f : α → β} {g : β → γ} (h1 : PEqualNP.Library.ComputableInPolyTime ea eb f)
    (h2 : PEqualNP.Library.ComputableInPolyTime eb ec g) :
    PEqualNP.Library.ComputableInPolyTime ea ec (fun a => g (f a)) := by
  obtain ⟨c1⟩ := h1; obtain ⟨c2⟩ := h2
  exact PEqualNP.Library.Machines.comp_polyTime _ _ _ _ _ c1 c2

/-- the calculator's two- and one-number views -/
abbrev E3 : ℕ × ℕ × List Bool → List Bool := fun p => encodeNat p.1 ++ encodeNat p.2.1 ++ p.2.2
abbrev E2 : ℕ × List Bool → List Bool := fun p => encodeNat p.1 ++ p.2

/-- `push k` seen on the calculator: `(c, r) ↦ (k, c, r)`. -/
theorem push2 (k : ℕ) : PEqualNP.Library.ComputableInPolyTime E2 E3 (fun p => (k, p.1, p.2)) :=
  retype E2 E3 (fun p => (k, p.1, p.2)) (fun p => E2 p) (fun _ => rfl) (fun _ => by simp [E2, E3])
    (TMC.Stack.pushR_polyTime k)

/-- **Demo**: `(a, b, r) ↦ ((a + b) - 3, r)` as a chain add ∘ push 3 ∘ swap ∘ sub. -/
theorem demo : PEqualNP.Library.ComputableInPolyTime E3 E2 (fun p => (p.1 + p.2.1 - 3, p.2.2)) :=
  comp (comp (comp TMC.Calc.addR_polyTime (push2 3)) TMC.Stack.swapR_polyTime) TMC.Calc.subR_polyTime

abbrev E4 : ℕ × ℕ × ℕ × List Bool → List Bool :=
  fun q => encodeNat q.1 ++ encodeNat q.2.1 ++ encodeNat q.2.2.1 ++ q.2.2.2

/-- `dup` on a calculator holding at least two numbers -/
theorem dup3 : PEqualNP.Library.ComputableInPolyTime E3 E4 (fun p => (p.1, p.1, p.2.1, p.2.2)) :=
  retype E3 E4 _ (fun p => (p.1, encodeNat p.2.1 ++ p.2.2)) (fun _ => by simp [E3])
    (fun _ => by simp [E4]) TMC.Stack.dupR_polyTime

/-- `mul` on a calculator holding at least three numbers -/
theorem mul4 : PEqualNP.Library.ComputableInPolyTime E4 E3 (fun q => (q.1 * q.2.1, q.2.2.1, q.2.2.2)) :=
  retype E4 E3 _ (fun q => (q.1, q.2.1, encodeNat q.2.2.1 ++ q.2.2.2)) (fun _ => by simp [E4])
    (fun _ => by simp [E3]) TMC.Mul.mulR_polyTime

/-- **Demo 2**: the polynomial `(a, b) ↦ a² + b`, compiled as `dup; mul; add`. -/
theorem demo2 : PEqualNP.Library.ComputableInPolyTime E3 E2 (fun p => (p.1 * p.1 + p.2.1, p.2.2)) :=
  comp (comp dup3 mul4) TMC.Calc.addR_polyTime

end TMC.Pipeline

#print axioms TMC.Pipeline.demo2

#print axioms TMC.Pipeline.demo
