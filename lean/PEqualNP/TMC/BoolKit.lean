import PEqualNP.TMC.Poly

/-! # Bool assembly

* `vecB` : finitely many Bool-valued machines on the same input ⇒ a machine for the bit vector.
* `boolOf` : then any Boolean function `g` of those bits (through the decision-tree table).
* `andB`, `iteB`, `notB` : the usual special cases.
-/

namespace TMC.BoolKit
open TMC.Pipeline TMC.Atoms TMC.Pad PEqualNP.Library

/-- the bit vector of a nonempty list of Bool-valued machines. -/
theorem vecB {α : Type} {ea : α → List Bool} :
    ∀ (f : α → Bool) (fs : List (α → Bool)), ComputableInPolyTime ea Computability.encodeBool f →
      (∀ g ∈ fs, ComputableInPolyTime ea Computability.encodeBool g) →
      ComputableInPolyTime ea (fun y : List Bool => y) (fun a => (f :: fs).map (· a))
  | f, [], hf, _ => retype ea _ _ id (fun _ => rfl) (fun _ => rfl) hf
  | f, g :: gs, hf, hs => by
      have ih := vecB g gs (hs g (by simp)) (fun h hh => hs h (by simp [hh]))
      have h := fanC hf ih
      exact retype ea _ _ id (fun _ => rfl) (fun _ => rfl) h

theorem padTo_rep_self (l : List Bool) : padTo (List.replicate l.length false) l = l := by
  rw [padTo_of_le _ _ (by simp)]; simp

/-- **Any Boolean function** of finitely many polytime bits is polytime. -/
theorem boolOf {α : Type} {ea : α → List Bool} (f : α → Bool) (fs : List (α → Bool))
    (hf : ComputableInPolyTime ea Computability.encodeBool f)
    (hs : ∀ g ∈ fs, ComputableInPolyTime ea Computability.encodeBool g) (G : List Bool → Bool) :
    ComputableInPolyTime ea Computability.encodeBool (fun a => G ((f :: fs).map (· a))) := by
  have h := comp (vecB f fs hf hs) (TMC.Table.tableB_polyTime (fs.length + 1) G)
  refine retype ea _ _ id (fun _ => rfl) (fun a => ?_) h
  have := padTo_rep_self ((f :: fs).map (· a))
  simp only [List.length_map, List.length_cons, List.map_cons] at this
  simp only [List.map_cons, Function.comp, id] at *
  rw [this]

theorem andB {α : Type} {ea : α → List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime ea Computability.encodeBool f)
    (hg : ComputableInPolyTime ea Computability.encodeBool g) :
    ComputableInPolyTime ea Computability.encodeBool (fun a => f a && g a) := by
  have h := boolOf f [g] hf (by simpa using hg) (fun l => l.getD 0 false && l.getD 1 false)
  exact retype ea _ _ id (fun _ => rfl) (fun _ => by simp) h

theorem orB {α : Type} {ea : α → List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime ea Computability.encodeBool f)
    (hg : ComputableInPolyTime ea Computability.encodeBool g) :
    ComputableInPolyTime ea Computability.encodeBool (fun a => f a || g a) := by
  have h := boolOf f [g] hf (by simpa using hg) (fun l => l.getD 0 false || l.getD 1 false)
  exact retype ea _ _ id (fun _ => rfl) (fun _ => by simp) h

theorem notB {α : Type} {ea : α → List Bool} {f : α → Bool}
    (hf : ComputableInPolyTime ea Computability.encodeBool f) :
    ComputableInPolyTime ea Computability.encodeBool (fun a => !f a) := by
  have h := boolOf f [] hf (by simp) (fun l => !l.getD 0 false)
  exact retype ea _ _ id (fun _ => rfl) (fun _ => by simp) h

theorem iteB {α : Type} {ea : α → List Bool} {c f g : α → Bool}
    (hc : ComputableInPolyTime ea Computability.encodeBool c)
    (hf : ComputableInPolyTime ea Computability.encodeBool f)
    (hg : ComputableInPolyTime ea Computability.encodeBool g) :
    ComputableInPolyTime ea Computability.encodeBool (fun a => if c a then f a else g a) := by
  have h := boolOf c [f, g] hc (by simp; exact ⟨hf, hg⟩)
    (fun l => if l.getD 0 false then l.getD 1 false else l.getD 2 false)
  exact retype ea _ _ id (fun _ => rfl) (fun _ => by simp) h

/-- big conjunction of finitely many polytime predicates (`true` when empty). -/
theorem allB {α : Type} {ea : α → List Bool} (fs : List (α → Bool))
    (hs : ∀ g ∈ fs, ComputableInPolyTime ea Computability.encodeBool g)
    (h0 : ComputableInPolyTime ea Computability.encodeBool (fun _ => true)) :
    ComputableInPolyTime ea Computability.encodeBool (fun a => fs.all (· a)) := by
  have h := boolOf (fun _ => true) fs h0 hs (fun l => l.all id)
  exact retype ea _ _ id (fun _ => rfl) (fun a => by simp [List.all_map]) h

end TMC.BoolKit

#print axioms TMC.BoolKit.iteB
#print axioms TMC.BoolKit.allB
