import PEqualNP.TMC.Lookup

/-! # Powers and the tableau step count

* `powR c : (a, r) ↦ (a ^ c, r)` on the calculator, for any constant `c`.
* `lenB : (x, i) ↦ encodeNat |x|` and `nuB : (x, i) ↦ encodeNat (ν i)` on the Bool form.
* `stepsB c : (x, i) ↦ encodeNat (2 ^ |x| * (|x| + 1) ^ c + c)`, the step count `T` of the
  succinct-tableau rows.
-/

namespace TMC.Poly
open TMC.Pipeline TMC.Atoms TMC.Bridge TMC.Pad PEqualNP.CircuitLowerBounds PEqualNP.Library

theorem powR : ∀ c : ℕ, ComputableInPolyTime E2 E2 (fun p : ℕ × List Bool => (p.1 ^ c, p.2))
  | 0 => by
      have h := comp TMC.Stack.dropR_polyTime (TMC.Stack.pushR_polyTime 1)
      refine retype E2 E2 _ id (fun _ => rfl) (fun p => ?_) h
      simp
  | c + 1 => by
      have h2 : ComputableInPolyTime E3 E3 (fun p : ℕ × ℕ × List Bool => (p.1 ^ c, p.2.1, p.2.2)) :=
        retype E3 E3 _ (fun p => (p.1, encodeNat p.2.1 ++ p.2.2)) (fun _ => by simp [E3, E2])
          (fun _ => by simp [E3, E2]) (powR c)
      have h := comp (comp TMC.Stack.dupR_polyTime h2) TMC.Mul.mulR_polyTime
      refine retype E2 E2 _ id (fun _ => rfl) (fun p => ?_) h
      simp [pow_succ]

/-- `(x, i) ↦ (|x|, ν i)` as two calculator numbers. -/
theorem lenNuB : ComputableInPolyTime EB (fun q : ℕ × ℕ => encodeNat q.1 ++ encodeNat q.2)
    (fun p : List Bool × List Bool => (p.1.length, nu p.2)) := by
  have h1 := comp (TMC.Index.euB_polyTime 0) eIn_polyTime
  have hd := retype (fun p : ℕ × ℕ × ℕ => encodeNat p.1 ++ encodeNat p.2.1 ++ encodeNat p.2.2)
    (fun q : ℕ × ℕ => encodeNat q.1 ++ encodeNat q.2) (fun p : ℕ × ℕ × ℕ => (p.2.1, p.2.2))
    (fun p => (p.1, encodeNat p.2.1 ++ encodeNat p.2.2)) (fun _ => by simp) (fun _ => rfl)
    TMC.Stack.dropR_polyTime
  have h := comp h1 hd
  exact h

/-- `(x, i) ↦ |x|`. -/
theorem lenB : ComputableInPolyTime EB encodeNat (fun p : List Bool × List Bool => p.1.length) := by
  have hs := retype (fun q : ℕ × ℕ => encodeNat q.1 ++ encodeNat q.2) (fun q : ℕ × ℕ => encodeNat q.1 ++ encodeNat q.2)
    (fun q : ℕ × ℕ => (q.2, q.1)) (fun q => (q.1, q.2, [])) (fun _ => by simp) (fun _ => by simp)
    TMC.Stack.swapR_polyTime
  have hd := retype (fun q : ℕ × ℕ => encodeNat q.1 ++ encodeNat q.2) encodeNat (fun q : ℕ × ℕ => q.2)
    (fun q => (q.1, encodeNat q.2)) (fun _ => rfl) (fun _ => rfl) TMC.Stack.dropR_polyTime
  have h := comp (comp lenNuB hs) hd
  exact h

/-- `(x, i) ↦ ν i`. -/
theorem nuB : ComputableInPolyTime EB encodeNat (fun p : List Bool × List Bool => nu p.2) := by
  have hd := retype (fun q : ℕ × ℕ => encodeNat q.1 ++ encodeNat q.2) encodeNat (fun q : ℕ × ℕ => q.2)
    (fun q => (q.1, encodeNat q.2)) (fun _ => rfl) (fun _ => rfl) TMC.Stack.dropR_polyTime
  have h := comp lenNuB hd
  exact h

/-- one-number calculator map lifted to a number-valued machine: `g` after `f`. -/
theorem post {α : Type} {ea : α → List Bool} {f : α → ℕ} (hf : ComputableInPolyTime ea encodeNat f)
    {g : ℕ → ℕ} (hg : ComputableInPolyTime E2 E2 (fun p : ℕ × List Bool => (g p.1, p.2))) :
    ComputableInPolyTime ea encodeNat (fun a => g (f a)) := by
  have hg' := retype encodeNat encodeNat g (fun a => (a, [])) (fun _ => by simp) (fun _ => by simp) hg
  have h := comp hf hg'
  exact h

/-- **Step count** `T = 2 ^ |x| * (|x| + 1) ^ c + c`. -/
theorem stepsB (c : ℕ) : ComputableInPolyTime EB encodeNat
    (fun p : List Bool × List Bool => 2 ^ p.1.length * (p.1.length + 1) ^ c + c) := by
  -- (|x| + 1) ^ c
  have hadd1 : ComputableInPolyTime E2 E2 (fun p : ℕ × List Bool => (p.1 + 1, p.2)) := by
    have h := comp (TMC.Pipeline.push2 1) TMC.Calc.addR_polyTime
    refine retype E2 E2 _ id (fun _ => rfl) (fun p => ?_) h
    simp [Nat.add_comm]
  have hpw := post (g := fun a => a ^ c) (post (g := fun a => a + 1) lenB hadd1) (powR c)
  -- 2 ^ |x| * ...
  have hm := comp (fanC pow2B_polyTime hpw)
    (retype (fun q : ℕ × ℕ => encodeNat q.1 ++ encodeNat q.2) encodeNat (fun q : ℕ × ℕ => q.1 * q.2)
      (fun q => (q.1, q.2, [])) (fun _ => by simp) (fun _ => by simp) TMC.Mul.mulR_polyTime)
  have haddc : ComputableInPolyTime E2 E2 (fun p : ℕ × List Bool => (p.1 + c, p.2)) := by
    have h := comp (TMC.Pipeline.push2 c) TMC.Calc.addR_polyTime
    refine retype E2 E2 _ id (fun _ => rfl) (fun p => ?_) h
    simp [Nat.add_comm]
  have h := post (g := fun a => a + c) hm haddc
  exact h

end TMC.Poly

#print axioms TMC.Poly.stepsB
#print axioms TMC.Poly.nuB
