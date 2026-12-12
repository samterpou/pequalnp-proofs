import PEqualNP.TMC.Pipeline
import PEqualNP.Library.Machines.Pairing
import PEqualNP.Library.Machines.FirstGRun

/-! # Typed fan-out: run two machines on the same typed input

For any typed input encoding `ea : α → List Bool` and machines for `f : α → β`, `g : α → γ`
(outputs over `Bool`), `fan` gives a machine for `a ↦ (f a, g a)` written with `encodePair`.
No totality is needed: the machines are only ever run on encodings `ea a`.
Built from the Library's `cpt_dup`, `cpt_swap` and the typed `Gen.first_polyTime`.
-/

namespace TMC.Fan
open PEqualNP.Library PEqualNP.Library.Machines

theorem gpair_eq (p : List Bool × List Bool) : Gen.gpair p = encodePair p := rfl

/-- Act on the first component, typed: `(a, d) ↦ (f a, d)`. -/
theorem firstT {α β δ : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    (h : ComputableInPolyTime ea eb f) (ed : δ → List Bool) :
    ComputableInPolyTime (fun p : α × δ => encodePair (ea p.1, ed p.2))
      (fun p : β × δ => encodePair (eb p.1, ed p.2)) (fun p => (f p.1, p.2)) := by
  obtain ⟨c⟩ := h
  have h1 : ComputableInPolyTime (fun p : α × List Bool => encodePair (ea p.1, p.2))
      (fun p : β × List Bool => encodePair (eb p.1, p.2)) (fun p => (f p.1, p.2)) :=
    Gen.first_polyTime (C := Bool) ea eb f c
  exact TMC.Pipeline.retype _ _ _ (fun p => (p.1, ed p.2)) (fun _ => rfl) (fun _ => rfl) h1

/-- Typed duplication: `a ↦ (a, a)`. -/
theorem dupT {α : Type} (ea : α → List Bool) :
    ComputableInPolyTime ea (fun p : α × α => encodePair (ea p.1, ea p.2)) (fun a => (a, a)) :=
  TMC.Pipeline.retype ea _ _ ea (fun _ => rfl) (fun _ => rfl) cpt_dup

/-- Typed swap: `(b, d) ↦ (d, b)`. -/
theorem swapT {β δ : Type} (eb : β → List Bool) (ed : δ → List Bool) :
    ComputableInPolyTime (fun p : β × δ => encodePair (eb p.1, ed p.2))
      (fun p : δ × β => encodePair (ed p.1, eb p.2)) (fun p => (p.2, p.1)) :=
  TMC.Pipeline.retype _ _ _ (fun p => (eb p.1, ed p.2)) (fun _ => rfl) (fun _ => rfl) cpt_swap

/-- **Fan-out**: `a ↦ (f a, g a)`. -/
theorem fan {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : α → γ} (hf : ComputableInPolyTime ea eb f) (hg : ComputableInPolyTime ea ec g) :
    ComputableInPolyTime ea (fun q : β × γ => encodePair (eb q.1, ec q.2)) (fun a => (f a, g a)) :=
  -- a ↦ (a, a) ↦ (f a, a) ↦ (a, f a) ↦ (g a, f a) ↦ (f a, g a)
  TMC.Pipeline.comp (TMC.Pipeline.comp (TMC.Pipeline.comp (TMC.Pipeline.comp (dupT ea) (firstT hf ea))
    (swapT eb ea)) (firstT hg eb)) (swapT ec eb)

/-- Apply a two-argument machine after a fan-out: `a ↦ h (f a, g a)`. -/
theorem fan2 {α β γ ε : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {ee : ε → List Bool} {f : α → β} {g : α → γ} {k : β × γ → ε}
    (hf : ComputableInPolyTime ea eb f) (hg : ComputableInPolyTime ea ec g)
    (hk : ComputableInPolyTime (fun q : β × γ => encodePair (eb q.1, ec q.2)) ee k) :
    ComputableInPolyTime ea ee (fun a => k (f a, g a)) :=
  TMC.Pipeline.comp (fan hf hg) hk

end TMC.Fan

#print axioms TMC.Fan.fan
