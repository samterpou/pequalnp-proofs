import PEqualNP.Library.Machines.FirstGRun
import PEqualNP.Library.Machines.ComposeTime
import PEqualNP.TMC.Fan
import PEqualNP.Library.Evasion.Clock

/-! # Timed combinators: explicit step bounds through composition and fan-out

`ComputableInPolyTime` forgets the polynomial. Rows such as KANNAN-ILP (2b49f8e69cde) fix the
step bound (`ComputableInTime … T` with a given `T`), so the combinators are needed with the time
kept explicit. This file gives:

* `gfirstL_time`: run a machine on the first component of a typed pair, with the output length
  bounded by a monotone function of the input length (the Library's `gfirst_time` takes a
  constant bound).
-/

namespace TMC.Timed
open Turing PEqualNP.Library PEqualNP.Library.Machines

/-- Running a machine on the first component of a typed pair, with an explicit time bound and an
output length bounded by a monotone function of the input length. -/
theorem gfirstL_time {α β γ A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [Inhabited A] [Inhabited B] [Inhabited C]
    (ea : α → List A) (eb : β → List B) (ec : γ → List C) (f : α → β) (t len : ℕ → ℕ)
    (ht : Monotone t) (hl : Monotone len) (hL : ∀ a, (eb (f a)).length ≤ len (ea a).length)
    (h : ComputableInTime ea eb f t) :
    ComputableInTime (fun p : α × γ => Gen.gpair (ea p.1, ec p.2))
      (fun p : β × γ => Gen.gpair (eb p.1, ec p.2)) (fun p => (f p.1, p.2))
      (fun n => t n + 2 * n + 2 * len n + 5) := by
  obtain ⟨c, hc⟩ := h
  let e₀ : A → c.tm.Γ c.tm.k₀ := fun a => c.inputAlphabet.invFun a
  let e₁ : c.tm.Γ c.tm.k₁ → B := fun y => c.outputAlphabet y
  let T : ℕ → ℕ := fun n => t n + 2 * n + 2 * len n + 5
  have key : ∀ p : α × γ, ∃ n, n ≤ T (Gen.gpair (ea p.1, ec p.2)).length ∧
      (flip bind (TM2.step (Gen.firstProg c.tm C e₀ e₁)))^[n]
          (some (initList (Gen.firstM c.tm C e₀ e₁) (Gen.gpair (ea p.1, ec p.2)))) =
        some (haltList (Gen.firstM c.tm C e₀ e₁) (Gen.gpair (eb (f p.1), ec p.2))) := by
    rintro ⟨a, w⟩
    have hs : ∃ s, s ≤ c.time (ea a).length ∧
        (flip bind (TM2.step c.tm.m))^[s] (some (initList c.tm ((ea a).map e₀))) =
          some (haltList c.tm (List.map c.outputAlphabet.invFun (eb (f a)))) :=
      ⟨(c.outputsFun a).steps, (c.outputsFun a).steps_le_m, (c.outputsFun a).evals_in_steps⟩
    obtain ⟨s, b1, h⟩ := hs
    obtain ⟨n, hn, hrun⟩ := Gen.first_run (C := C) e₀ e₁ (ea a) (ec w) _ s h
    have hm : (List.map c.outputAlphabet.invFun (eb (f a))).map e₁ = eb (f a) := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id (eb (f a))]
      exact List.map_congr_left fun y _ => c.outputAlphabet.right_inv y
    rw [hm] at hrun
    refine ⟨n, hn.trans ?_, hrun⟩
    have b2 : c.time (ea a).length ≤ t ((ea a).length + (ec w).length) :=
      (hc _).trans (ht (by omega))
    have b3 : (eb (f a)).length ≤ len ((ea a).length + (ec w).length) :=
      (hL a).trans (hl (by omega))
    simp only [T, Gen.gpair_length, List.length_map]
    omega
  exact ⟨{
    tm := Gen.firstM c.tm C e₀ e₁
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := T
    outputsFun := fun p =>
      { steps := Classical.choose (key p)
        evals_in_steps := by
          have hm : ∀ (γ : Type) (l : List γ), List.map (Equiv.refl γ).invFun l = l :=
            fun γ l => by simp
          exact (congrArg (fun l => (flip bind (TM2.step (Gen.firstProg c.tm C e₀ e₁)))^[
            Classical.choose (key p)] (some (initList (Gen.firstM c.tm C e₀ e₁) l)))
            (hm _ (Gen.gpair (ea p.1, ec p.2)))).trans ((Classical.choose_spec (key p)).2.trans
            (congrArg (fun l => some (haltList (Gen.firstM c.tm C e₀ e₁) l))
              (hm _ (Gen.gpair (eb (f p.1), ec p.2))).symm))
        steps_le_m := (Classical.choose_spec (key p)).1 } }, fun _ => le_rfl⟩

/-- Weakening the time bound. -/
theorem mono {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β} {t t' : ℕ → ℕ}
    (h : ComputableInTime ea eb f t) (ht : ∀ n, t n ≤ t' n) : ComputableInTime ea eb f t' := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun n => (hc n).trans (ht n)⟩

private theorem fm_some {α β γ : Type} (h : α → β) (φ : β → Option γ) (g : α → γ)
    (hφ : ∀ a, φ (h a) = some (g a)) (l : List α) : (l.map h).filterMap φ = l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [hφ, ih]

private theorem fm_none {α β γ : Type} (h : α → β) (φ : β → Option γ)
    (hφ : ∀ a, φ (h a) = none) (l : List α) : (l.map h).filterMap φ = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [hφ, ih]

/-- Typed duplication `a ↦ (a, a)` in `4 n + 4` steps. -/
theorem dupT_time {α : Type} (ea : α → List Bool) :
    ComputableInTime ea (fun p : α × α => encodePair (ea p.1, ea p.2)) (fun a => (a, a))
      (fun n => 4 * n + 4) := by
  refine PEqualNP.Library.Evasion.tp_time _ _ _ (fun b : Bool => some (Sum.inl b))
    (fun b : Bool => some (Sum.inr b)) (Sum.inl true) ?_
  intro a
  have h1 := fm_some (fun b : Bool => b) (fun b : Bool => some (Sum.inl (β := Bool) b))
    Sum.inl (fun _ => rfl) (ea a)
  have h2 := fm_some (fun b : Bool => b) (fun b : Bool => some (Sum.inr (α := Bool) b))
    Sum.inr (fun _ => rfl) (ea a)
  simp only [List.map_id'] at h1 h2
  simp only [encodePair, h1, h2]

/-- Typed swap `(b, d) ↦ (d, b)` in `4 n + 4` steps. -/
theorem swapT_time {β δ : Type} (eb : β → List Bool) (ed : δ → List Bool) :
    ComputableInTime (fun p : β × δ => encodePair (eb p.1, ed p.2))
      (fun p : δ × β => encodePair (ed p.1, eb p.2)) (fun p => (p.2, p.1)) (fun n => 4 * n + 4) := by
  refine PEqualNP.Library.Evasion.tp_time _ _ _
    (fun s : Bool ⊕ Bool => Sum.elim (fun _ => none) (fun b => some (Sum.inl b)) s)
    (fun s : Bool ⊕ Bool => Sum.elim (fun b => some (Sum.inr b)) (fun _ => none) s) (Sum.inl true) ?_
  rintro ⟨x, w⟩
  simp only [encodePair, List.filterMap_append]
  rw [fm_none Sum.inl _ (fun _ => rfl) (eb x),
    fm_some Sum.inr _ Sum.inl (fun _ => rfl) (ed w),
    fm_some Sum.inl _ Sum.inr (fun _ => rfl) (eb x),
    fm_none Sum.inr _ (fun _ => rfl) (ed w)]
  simp

/-- Typed first-component action with time kept explicit (on `encodePair`). -/
theorem firstT_time {α β δ : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    {t len : ℕ → ℕ} (ht : Monotone t) (hl : Monotone len)
    (hL : ∀ a, (eb (f a)).length ≤ len (ea a).length)
    (h : ComputableInTime ea eb f t) (ed : δ → List Bool) :
    ComputableInTime (fun p : α × δ => encodePair (ea p.1, ed p.2))
      (fun p : β × δ => encodePair (eb p.1, ed p.2)) (fun p => (f p.1, p.2))
      (fun n => t n + 2 * n + 2 * len n + 5) :=
  gfirstL_time (C := Bool) ea eb ed f t len ht hl hL h

theorem len_pair (x y : List Bool) : (encodePair (x, y)).length = x.length + y.length := by
  simp [encodePair]

/-- **Timed fan-out** `a ↦ (f a, g a)`. With `S n = 2 n + lf (2 n)` and `B n = S n + lg (S n)`,
the bound is `tf (B n) + tg (B n) + 40 B n + 40`. -/
theorem fan_time {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : α → γ} {tf tg lf lg : ℕ → ℕ}
    (mtf : Monotone tf) (mtg : Monotone tg) (mlf : Monotone lf) (mlg : Monotone lg)
    (hlf : ∀ a, (eb (f a)).length ≤ lf (ea a).length)
    (hlg : ∀ a, (ec (g a)).length ≤ lg (ea a).length)
    (hf : ComputableInTime ea eb f tf) (hg : ComputableInTime ea ec g tg) :
    ComputableInTime ea (fun q : β × γ => encodePair (eb q.1, ec q.2)) (fun a => (f a, g a))
      (fun n => tf (2 * n + lf (2 * n) + lg (2 * n + lf (2 * n))) +
        tg (2 * n + lf (2 * n) + lg (2 * n + lf (2 * n))) +
        40 * (2 * n + lf (2 * n) + lg (2 * n + lf (2 * n))) + 40) := by
  have F1 := firstT_time mtf mlf hlf hf ea
  have G1 := firstT_time mtg mlg hlg hg eb
  have mF : Monotone (fun n => tf n + 2 * n + 2 * lf n + 5) := by
    intro a b h; have := mtf h; have := mlf h; simp only; omega
  have mG : Monotone (fun n => tg n + 2 * n + 2 * lg n + 5) := by
    intro a b h; have := mtg h; have := mlg h; simp only; omega
  have mS : Monotone (fun n : ℕ => 4 * n + 4) := by intro a b h; simp only; omega
  have c1 := comp_time _ _ _ _ _ _ _ (fun n => 2 * n) (dupT_time ea) F1 mF
    (fun a => by simp [len_pair]; omega)
  have c2 := comp_time _ _ _ _ _ _ _ (fun n => lf n + n) c1 (swapT_time eb ea) mS
    (fun a => by simp only [len_pair]; have := hlf a; omega)
  have c3 := comp_time _ _ _ _ _ _ _ (fun n => n + lf n) c2 G1 mG
    (fun a => by simp only [len_pair]; have := hlf a; omega)
  have c4 := comp_time _ _ _ _ _ _ _ (fun n => lg n + lf n) c3 (swapT_time ec eb) mS
    (fun a => by simp only [len_pair]; have := hlf a; have := hlg a; omega)
  refine mono c4 (fun n => ?_)
  have l1 : lf n ≤ lf (2 * n) := mlf (by omega)
  have e1 : n + lf n ≤ 2 * n + lf (2 * n) := by omega
  have l2 : lg n ≤ lg (2 * n + lf (2 * n)) := mlg (by omega)
  have l3 : lg (n + lf n) ≤ lg (2 * n + lf (2 * n)) := mlg e1
  have t1 : tf (2 * n) ≤ tf (2 * n + lf (2 * n) + lg (2 * n + lf (2 * n))) := mtf (by omega)
  have t2 : tg (n + lf n) ≤ tg (2 * n + lf (2 * n) + lg (2 * n + lf (2 * n))) := mtg (by omega)
  omega

end TMC.Timed
