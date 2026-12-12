import Mathlib

/-!
# TMC core: structured programs compiled to Mathlib TM2 machines, with exact step counts

A `Blk` is a straight-line (branching, loop-free) block of stack operations; one TM2 step
executes a whole block. A `Prog` composes blocks with `seq`, `ite` and `whil`. `Run p s s' t`
is the big-step semantics with cost `t` = number of TM2 steps. `code p` compiles `p` to TM2
statements over the finite label type `Lbl p`, and `run_code` shows the compiled machine goes
from the entry label to the continuation label in exactly `t` steps.
-/

namespace TMC
open Turing

variable {K : Type} [DecidableEq K] {Γ : K → Type} {σ : Type}

/-- Stacks. -/
abbrev Stk (Γ : K → Type) := ∀ k, List (Γ k)

/-- A loop-free block of stack operations. -/
inductive Blk (Γ : K → Type) (σ : Type) : Type
  | push (k : K) (f : σ → Γ k) (b : Blk Γ σ)
  | peek (k : K) (f : σ → Option (Γ k) → σ) (b : Blk Γ σ)
  | pop (k : K) (f : σ → Option (Γ k) → σ) (b : Blk Γ σ)
  | load (f : σ → σ) (b : Blk Γ σ)
  | branch (c : σ → Bool) (b₁ b₂ : Blk Γ σ)
  | done

namespace Blk

/-- Semantics of a block. -/
def run : Blk Γ σ → σ × Stk Γ → σ × Stk Γ
  | push k f b, (v, S) => run b (v, Function.update S k (f v :: S k))
  | peek k f b, (v, S) => run b (f v (S k).head?, S)
  | pop k f b, (v, S) => run b (f v (S k).head?, Function.update S k (S k).tail)
  | load f b, (v, S) => run b (f v, S)
  | branch c b₁ b₂, (v, S) => cond (c v) (run b₁ (v, S)) (run b₂ (v, S))
  | done, s => s

/-- A block as a TM2 statement that jumps to `g` (a function of the final state) at the end. -/
def toStmt {Λ : Type} : Blk Γ σ → (σ → Λ) → TM2.Stmt Γ Λ σ
  | push k f b, g => .push k f (toStmt b g)
  | peek k f b, g => .peek k f (toStmt b g)
  | pop k f b, g => .pop k f (toStmt b g)
  | load f b, g => .load f (toStmt b g)
  | branch c b₁ b₂, g => .branch c (toStmt b₁ g) (toStmt b₂ g)
  | done, g => .goto g

theorem stepAux_toStmt {Λ : Type} (b : Blk Γ σ) (g : σ → Λ) (v : σ) (S : Stk Γ) :
    TM2.stepAux (toStmt b g) v S =
      ⟨some (g (b.run (v, S)).1), (b.run (v, S)).1, (b.run (v, S)).2⟩ := by
  induction b generalizing v S with
  | push k f b ih => simp [toStmt, run, TM2.stepAux, ih]
  | peek k f b ih => simp [toStmt, run, TM2.stepAux, ih]
  | pop k f b ih => simp [toStmt, run, TM2.stepAux, ih]
  | load f b ih => simp [toStmt, run, TM2.stepAux, ih]
  | branch c b₁ b₂ ih₁ ih₂ =>
    cases h : c v <;> simp [toStmt, run, TM2.stepAux, h, ih₁, ih₂]
  | done => simp [toStmt, run, TM2.stepAux]

end Blk

/-- Structured programs. -/
inductive Prog (Γ : K → Type) (σ : Type) : Type
  | blk (b : Blk Γ σ)
  | seq (p q : Prog Γ σ)
  | ite (c : σ → Bool) (p q : Prog Γ σ)
  | whil (c : σ → Bool) (p : Prog Γ σ)

namespace Prog

/-- Big-step semantics with the exact number of TM2 steps. -/
inductive Run : Prog Γ σ → σ × Stk Γ → σ × Stk Γ → ℕ → Prop
  | blk (b : Blk Γ σ) (s) : Run (blk b) s (b.run s) 1
  | seq {p q s s₁ s₂ t₁ t₂} : Run p s s₁ t₁ → Run q s₁ s₂ t₂ → Run (seq p q) s s₂ (t₁ + t₂)
  | ite_t {c p q s s' t} : c s.1 = true → Run p s s' t → Run (ite c p q) s s' (t + 1)
  | ite_f {c p q s s' t} : c s.1 = false → Run q s s' t → Run (ite c p q) s s' (t + 1)
  | whil_t {c p s s₁ s₂ t₁ t₂} : c s.1 = true → Run p s s₁ t₁ → Run (whil c p) s₁ s₂ t₂ →
      Run (whil c p) s s₂ (t₁ + t₂ + 1)
  | whil_f {c p s} : c s.1 = false → Run (whil c p) s s 1

/-- The label type of the compiled program. -/
def Lbl : Prog Γ σ → Type
  | blk _ => Unit
  | seq p q => Lbl p ⊕ Lbl q
  | ite _ p q => Unit ⊕ (Lbl p ⊕ Lbl q)
  | whil _ p => Unit ⊕ Lbl p

instance instFintypeLbl : ∀ p : Prog Γ σ, Fintype (Lbl p)
  | blk _ => inferInstanceAs (Fintype Unit)
  | seq p q => @instFintypeSum _ _ (instFintypeLbl p) (instFintypeLbl q)
  | ite _ p q => @instFintypeSum _ _ _ (@instFintypeSum _ _ (instFintypeLbl p) (instFintypeLbl q))
  | whil _ p => @instFintypeSum _ _ _ (instFintypeLbl p)

/-- The entry label. -/
def entry : (p : Prog Γ σ) → Lbl p
  | blk _ => ()
  | seq p _ => Sum.inl (entry p)
  | ite _ _ _ => Sum.inl ()
  | whil _ _ => Sum.inl ()

/-- Compiled code: labels of `p` are placed into `Λ` by `emb`; `k` is the continuation. -/
def code {Λ : Type} : (p : Prog Γ σ) → (Lbl p → Λ) → Λ → Lbl p → TM2.Stmt Γ Λ σ
  | blk b, _, k, _ => b.toStmt (fun _ => k)
  | seq p q, emb, k, Sum.inl x => code p (emb ∘ Sum.inl) (emb (Sum.inr (entry q))) x
  | seq _ q, emb, k, Sum.inr y => code q (emb ∘ Sum.inr) k y
  | ite c p q, emb, _, Sum.inl _ =>
      .branch c (.goto fun _ => emb (Sum.inr (Sum.inl (entry p))))
        (.goto fun _ => emb (Sum.inr (Sum.inr (entry q))))
  | ite _ p _, emb, k, Sum.inr (Sum.inl x) => code p (emb ∘ Sum.inr ∘ Sum.inl) k x
  | ite _ _ q, emb, k, Sum.inr (Sum.inr y) => code q (emb ∘ Sum.inr ∘ Sum.inr) k y
  | whil c p, emb, k, Sum.inl _ =>
      .branch c (.goto fun _ => emb (Sum.inr (entry p))) (.goto fun _ => k)
  | whil _ p, emb, _, Sum.inr x => code p (emb ∘ Sum.inr) (emb (Sum.inl ())) x

/-- `n` steps of a TM2 machine from a configuration. -/
abbrev iter {Λ : Type} (M : Λ → TM2.Stmt Γ Λ σ) (n : ℕ) (c : TM2.Cfg Γ Λ σ) :
    Option (TM2.Cfg Γ Λ σ) :=
  (flip Option.bind (TM2.step M))^[n] (some c)

theorem iter_add {Λ : Type} (M : Λ → TM2.Stmt Γ Λ σ) (m n : ℕ) (c c' : TM2.Cfg Γ Λ σ)
    (h : iter M m c = some c') : iter M (m + n) c = iter M n c' := by
  simp only [iter] at *
  rw [add_comm, Function.iterate_add_apply, h]

theorem iter_one {Λ : Type} (M : Λ → TM2.Stmt Γ Λ σ) (l : Λ) (v : σ) (S : Stk Γ) :
    iter M 1 ⟨some l, v, S⟩ = some (TM2.stepAux (M l) v S) := rfl

/-- The main simulation theorem. -/
theorem run_code {Λ : Type} (M : Λ → TM2.Stmt Γ Λ σ) :
    ∀ {p : Prog Γ σ} {s s' : σ × Stk Γ} {t : ℕ}, Run p s s' t →
    ∀ (emb : Lbl p → Λ) (k : Λ), (∀ x, M (emb x) = code p emb k x) →
      iter M t ⟨some (emb (entry p)), s.1, s.2⟩ = some ⟨some k, s'.1, s'.2⟩ := by
  intro p s s' t h
  induction h with
  | blk b s =>
    intro emb k hM
    rw [iter_one, hM]
    simp [code, Blk.stepAux_toStmt]
  | @seq p q s s₁ s₂ t₁ t₂ _ _ ih₁ ih₂ =>
    intro emb k hM
    have h1 := ih₁ (emb ∘ Sum.inl) (emb (Sum.inr (entry q))) (fun x => hM (Sum.inl x))
    have h2 := ih₂ (emb ∘ Sum.inr) k (fun y => hM (Sum.inr y))
    exact (iter_add M t₁ t₂ _ _ h1).trans h2
  | @ite_t c p q s s' t hc _ ih =>
    intro emb k hM
    have h0 : iter M 1 ⟨some (emb (entry (ite c p q))), s.1, s.2⟩ =
        some ⟨some (emb (Sum.inr (Sum.inl (entry p)))), s.1, s.2⟩ := by
      rw [iter_one, hM]; simp [code, entry, TM2.stepAux, hc]
    rw [add_comm, iter_add M 1 t _ _ h0]
    exact ih (emb ∘ Sum.inr ∘ Sum.inl) k (fun x => hM (Sum.inr (Sum.inl x)))
  | @ite_f c p q s s' t hc _ ih =>
    intro emb k hM
    have h0 : iter M 1 ⟨some (emb (entry (ite c p q))), s.1, s.2⟩ =
        some ⟨some (emb (Sum.inr (Sum.inr (entry q)))), s.1, s.2⟩ := by
      rw [iter_one, hM]; simp [code, entry, TM2.stepAux, hc]
    rw [add_comm, iter_add M 1 t _ _ h0]
    exact ih (emb ∘ Sum.inr ∘ Sum.inr) k (fun x => hM (Sum.inr (Sum.inr x)))
  | @whil_t c p s s₁ s₂ t₁ t₂ hc _ _ ih₁ ih₂ =>
    intro emb k hM
    have h1 := ih₁ (emb ∘ Sum.inr) (emb (Sum.inl ())) (fun x => hM (Sum.inr x))
    have h0 : iter M 1 ⟨some (emb (entry (whil c p))), s.1, s.2⟩ =
        some ⟨some ((emb ∘ Sum.inr) (entry p)), s.1, s.2⟩ := by
      rw [iter_one, hM]; simp [code, entry, TM2.stepAux, hc]; rfl
    have h2 := ih₂ emb k hM
    rw [show t₁ + t₂ + 1 = 1 + (t₁ + t₂) by omega, iter_add M 1 _ _ _ h0]
    exact (iter_add M t₁ t₂ _ _ h1).trans h2
  | @whil_f c p s hc =>
    intro emb k hM
    rw [iter_one, hM]; simp [code, entry, TM2.stepAux, hc]

/-- Determinism of `Run`. -/
theorem Run.det {p : Prog Γ σ} {s s₁ s₂ : σ × Stk Γ} {t₁ t₂ : ℕ}
    (h₁ : Run p s s₁ t₁) (h₂ : Run p s s₂ t₂) : s₁ = s₂ ∧ t₁ = t₂ := by
  induction h₁ generalizing s₂ t₂ with
  | blk b s => cases h₂; exact ⟨rfl, rfl⟩
  | seq _ _ ih₁ ih₂ =>
    cases h₂ with
    | seq ha hb =>
      obtain ⟨rfl, rfl⟩ := ih₁ ha
      obtain ⟨rfl, rfl⟩ := ih₂ hb
      exact ⟨rfl, rfl⟩
  | ite_t hc _ ih =>
    cases h₂ with
    | ite_t _ h => obtain ⟨rfl, rfl⟩ := ih h; exact ⟨rfl, rfl⟩
    | ite_f hc' _ => simp [hc] at hc'
  | ite_f hc _ ih =>
    cases h₂ with
    | ite_t hc' _ => simp [hc] at hc'
    | ite_f _ h => obtain ⟨rfl, rfl⟩ := ih h; exact ⟨rfl, rfl⟩
  | whil_t hc _ _ ih₁ ih₂ =>
    cases h₂ with
    | whil_t _ ha hb =>
      obtain ⟨rfl, rfl⟩ := ih₁ ha
      obtain ⟨rfl, rfl⟩ := ih₂ hb
      exact ⟨rfl, rfl⟩
    | whil_f hc' => simp [hc] at hc'
  | whil_f hc =>
    cases h₂ with
    | whil_t hc' _ _ => simp [hc] at hc'
    | whil_f _ => exact ⟨rfl, rfl⟩

/-- While loop with explicitly given iterates `F 0, …, F n`. -/
theorem Run.whil_iter {c : σ → Bool} {body : Prog Γ σ} :
    ∀ (n : ℕ) (F : ℕ → σ × Stk Γ) (T : ℕ → ℕ),
    (∀ i < n, c (F i).1 = true ∧ Run body (F i) (F (i + 1)) (T i)) → c (F n).1 = false →
    Run (whil c body) (F 0) (F n) ((∑ i ∈ Finset.range n, (T i + 1)) + 1) := by
  intro n
  induction n with
  | zero => intro F T _ hn; simpa using Run.whil_f hn
  | succ n ih =>
    intro F T h hn
    have h0 := h 0 (by omega)
    have hrest := ih (fun i => F (i + 1)) (fun i => T (i + 1))
      (fun i hi => h (i + 1) (by omega)) hn
    have := Run.whil_t h0.1 h0.2 hrest
    rw [Finset.sum_range_succ']
    convert this using 1
    ring

/-- Re-time a run. -/
theorem Run.retime {p : Prog Γ σ} {s s' : σ × Stk Γ} {t t' : ℕ} (h : Run p s s' t) (e : t = t') :
    Run p s s' t' := e ▸ h

/-- Re-target a run. -/
theorem Run.reto {p : Prog Γ σ} {s s' s'' : σ × Stk Γ} {t : ℕ} (h : Run p s s' t) (e : s' = s'') :
    Run p s s'' t := e ▸ h

end Prog
end TMC
