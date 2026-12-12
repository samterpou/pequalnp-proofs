import PEqualNP.TMC.Core
import PEqualNP.Defs.Base

/-!
# TMC wrapper: a structured program with a `Run` specification is a `TM2ComputableInTime`
-/

namespace TMC
open Turing

variable {K : Type} [DecidableEq K] [Fintype K] {Γ : K → Type} {σ : Type} [Fintype σ]

namespace Prog

/-- The bundled machine of a program: input stack `k₀`, output stack `k₁`, initial state `v₀`. -/
abbrev machine (p : Prog Γ σ) (k₀ k₁ : K) (v₀ : σ) [Fintype (Γ k₀)] : FinTM2 where
  K := K
  k₀ := k₀
  k₁ := k₁
  Γ := Γ
  Λ := Option (Lbl p)
  main := some (entry p)
  σ := σ
  initialState := v₀
  m := fun l => match l with
    | none => .halt
    | some x => code p some none x

/-- The starting stacks: `l` on stack `k₀`, the rest empty. -/
def initS (k₀ : K) (l : List (Γ k₀)) : Stk Γ := fun k =>
  @dite (List (Γ k)) (k = k₀) (inferInstance) (fun h => by rw [h]; exact l) fun _ => []

@[simp] theorem initS_self (k₀ : K) (l : List (Γ k₀)) : initS k₀ l k₀ = l := by
  simp [initS]

@[simp] theorem initS_ne (k₀ : K) (l : List (Γ k₀)) (k : K) (h : k ≠ k₀) : initS k₀ l k = [] := by
  simp [initS, h]

theorem initList_stk (p : Prog Γ σ) (k₀ k₁ : K) (v₀ : σ) [Fintype (Γ k₀)] (l : List (Γ k₀)) :
    (initList (machine p k₀ k₁ v₀) l).stk = initS k₀ l := rfl

theorem haltList_stk (p : Prog Γ σ) (k₀ k₁ : K) (v₀ : σ) [Fintype (Γ k₀)] (l : List (Γ k₁)) :
    (haltList (machine p k₀ k₁ v₀) l).stk = initS k₁ l := rfl

/-- A run from the initial to the final configuration gives a TM2 run in one more step. -/
theorem outputsInTime (p : Prog Γ σ) (k₀ k₁ : K) (v₀ : σ) [Fintype (Γ k₀)]
    (l : List (Γ k₀)) (l' : List (Γ k₁)) (t : ℕ)
    (h : Run p (v₀, initS k₀ l) (v₀, initS k₁ l') t) :
    iter (machine p k₀ k₁ v₀).m (t + 1) (initList (machine p k₀ k₁ v₀) l) =
      some (haltList (machine p k₀ k₁ v₀) l') := by
  have h1 := run_code (machine p k₀ k₁ v₀).m h some none (fun x => rfl)
  have e1 : initList (machine p k₀ k₁ v₀) l = ⟨some (some (entry p)), v₀, initS k₀ l⟩ := rfl
  rw [e1, iter_add _ t 1 _ _ h1]
  rfl

/-- The wrapper: a program meeting its specification within `T` steps computes `f` in time `T`. -/
theorem computableInTime {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (f : α → β)
    (p : Prog Γ σ) (k₀ k₁ : K) (v₀ : σ) [Fintype (Γ k₀)]
    (ein : Γ k₀ ≃ αΓ) (eout : Γ k₁ ≃ βΓ) (T : ℕ → ℕ)
    (h : ∀ a, ∃ t, t + 1 ≤ T (ea a).length ∧
      Run p (v₀, initS k₀ ((ea a).map ein.symm)) (v₀, initS k₁ ((eb (f a)).map eout.symm)) t) :
    PEqualNP.Library.ComputableInTime ea eb f T := by
  refine ⟨⟨⟨machine p k₀ k₁ v₀, ein, eout⟩, T, fun a => ?_⟩, fun n => le_rfl⟩
  exact ⟨⟨(h a).choose + 1, outputsInTime p k₀ k₁ v₀ _ _ _ (h a).choose_spec.2⟩,
    (h a).choose_spec.1⟩

/-- Polynomial-time wrapper: the step count is bounded by a polynomial in the input length. -/
theorem computableInPolyTime {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (f : α → β)
    (p : Prog Γ σ) (k₀ k₁ : K) (v₀ : σ) [Fintype (Γ k₀)]
    (ein : Γ k₀ ≃ αΓ) (eout : Γ k₁ ≃ βΓ) (P : Polynomial ℕ)
    (h : ∀ a, ∃ t, t + 1 ≤ P.eval (ea a).length ∧
      Run p (v₀, initS k₀ ((ea a).map ein.symm)) (v₀, initS k₁ ((eb (f a)).map eout.symm)) t) :
    PEqualNP.Library.ComputableInPolyTime ea eb f :=
  ⟨⟨⟨machine p k₀ k₁ v₀, ein, eout⟩, P, fun a =>
    ⟨⟨(h a).choose + 1, outputsInTime p k₀ k₁ v₀ _ _ _ (h a).choose_spec.2⟩, (h a).choose_spec.1⟩⟩⟩

/-- A bound `c * (n + 1) ^ d` is polynomial. -/
theorem polyBound (c d n : ℕ) : c * (n + 1) ^ d = (Polynomial.C c * (Polynomial.X + 1) ^ d).eval n := by
  simp

end Prog
end TMC
