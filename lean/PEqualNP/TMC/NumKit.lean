import PEqualNP.TMC.BoolKit

/-! # Number-valued machine combinators

For machines `f g : α → ℕ` (output `encodeNat`) on a common input format: `f + g`, `f * g`, `f - g`,
constants, and the Bool tests `f < g`, `f ≤ g`, `f = g`.
-/

namespace TMC.NumKit
open TMC.Pipeline TMC.Atoms PEqualNP.Library PEqualNP.CircuitLowerBounds

variable {α : Type} {ea : α → List Bool} {f g : α → ℕ}

abbrev E2N : ℕ × ℕ → List Bool := fun p => encodeNat p.1 ++ encodeNat p.2

theorem bin {β : Type} {eb : β → List Bool} {op : ℕ × ℕ → β}
    (hop : ComputableInPolyTime E2N eb op)
    (hf : ComputableInPolyTime ea encodeNat f) (hg : ComputableInPolyTime ea encodeNat g) :
    ComputableInPolyTime ea eb (fun a => op (f a, g a)) := by
  have h := comp (fanC hf hg) hop
  exact h

theorem addN (hf : ComputableInPolyTime ea encodeNat f) (hg : ComputableInPolyTime ea encodeNat g) :
    ComputableInPolyTime ea encodeNat (fun a => f a + g a) := bin TMC.Add.add_polyTime hf hg

theorem mulN (hf : ComputableInPolyTime ea encodeNat f) (hg : ComputableInPolyTime ea encodeNat g) :
    ComputableInPolyTime ea encodeNat (fun a => f a * g a) := bin TMC.Mul.mul_polyTime hf hg

theorem subN (hf : ComputableInPolyTime ea encodeNat f) (hg : ComputableInPolyTime ea encodeNat g) :
    ComputableInPolyTime ea encodeNat (fun a => f a - g a) := bin TMC.Sub.sub_polyTime hf hg

theorem ltN (hf : ComputableInPolyTime ea encodeNat f) (hg : ComputableInPolyTime ea encodeNat g) :
    ComputableInPolyTime ea Computability.encodeBool (fun a => decide (f a < g a)) :=
  bin TMC.Cmp.lt_polyTime hf hg

theorem leN (hf : ComputableInPolyTime ea encodeNat f) (hg : ComputableInPolyTime ea encodeNat g) :
    ComputableInPolyTime ea Computability.encodeBool (fun a => decide (f a ≤ g a)) :=
  bin TMC.Cmp.le_polyTime hf hg

theorem eqN (hf : ComputableInPolyTime ea encodeNat f) (hg : ComputableInPolyTime ea encodeNat g) :
    ComputableInPolyTime ea Computability.encodeBool (fun a => decide (f a = g a)) :=
  bin TMC.Cmp.eq_polyTime hf hg

/-- a constant, given any number-valued machine on the same input. -/
theorem constN (hf : ComputableInPolyTime ea encodeNat f) (k : ℕ) :
    ComputableInPolyTime ea encodeNat (fun _ => k) := by
  have hc : ComputableInPolyTime E2 E2 (fun p : ℕ × List Bool => (k, p.2)) := by
    have h := comp TMC.Stack.dropR_polyTime (TMC.Stack.pushR_polyTime k)
    exact retype E2 E2 _ id (fun _ => rfl) (fun _ => rfl) h
  have h := TMC.Poly.post (g := fun _ => k) hf hc
  exact h

end TMC.NumKit

#print axioms TMC.NumKit.constN
#print axioms TMC.NumKit.eqN
