import Mathlib
import PEqualNP.Defs.Base

-- ==== PEqualNP.TMC.Core
section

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
end


-- ==== PEqualNP.TMC.Lib
section

/-!
# TMC library: the Bool-stack model and verified subroutines

Model: stacks `Fin n`, every stack over `Bool`, machine state `Option Bool` (a one-symbol
accumulator). Subroutines start and end with the accumulator holding anything / `none`.
-/

namespace TMC
open Prog

variable {n : ℕ}

/-- Bool-stack programs with an accumulator. -/
abbrev BP (n : ℕ) := Prog (fun _ : Fin n => Bool) (Option Bool)
abbrev BB (n : ℕ) := Blk (fun _ : Fin n => Bool) (Option Bool)
abbrev BS (n : ℕ) := Fin n → List Bool

namespace B

/-- `acc := top of a`. -/
def peekA (a : Fin n) (b : BB n) : BB n := .peek a (fun _ o => o) b
/-- `acc := top of a`, and drop it. -/
def popA (a : Fin n) (b : BB n) : BB n := .pop a (fun _ o => o) b
/-- push `acc` (as `false` when empty) on `a`. -/
def pushA (a : Fin n) (b : BB n) : BB n := .push a (fun v => v.getD false) b
/-- push a constant. -/
def pushC (a : Fin n) (x : Bool) (b : BB n) : BB n := .push a (fun _ => x) b
/-- clear the accumulator. -/
def clr (b : BB n) : BB n := .load (fun _ => none) b

end B

/-- Is the accumulator full? -/
def full : Option Bool → Bool := fun v => v.isSome

/-- Move every symbol of `a` onto `b` (reversing). -/
def move (a b : Fin n) : BP n :=
  .seq (.blk (B.peekA a .done))
    (.whil full (.blk (B.popA a (B.pushA b (B.peekA a .done)))))

theorem move_run (a b : Fin n) (hab : a ≠ b) (v : Option Bool) (S : BS n) :
    Run (move a b) (v, S)
      (none, Function.update (Function.update S a []) b ((S a).reverse ++ S b))
      (2 * (S a).length + 2) := by
  set l := S a with hl
  set m := S b with hm
  let F : ℕ → Option Bool × BS n := fun i =>
    ((l.drop i).head?, Function.update (Function.update S a (l.drop i)) b ((l.take i).reverse ++ m))
  have hF0 : F 0 = ((S a).head?, S) := by
    simp only [F, List.drop_zero, List.take_zero, List.reverse_nil, List.nil_append, hl, hm]
    congr 1
    funext k
    by_cases hk : k = b
    · subst hk; simp
    · by_cases hka : k = a
      · subst hka; simp [hk]
      · simp [hk, hka]
  have hFn : F l.length = (none, Function.update (Function.update S a []) b (l.reverse ++ m)) := by
    simp [F]
  have key := Run.whil_iter (c := full)
    (body := .blk (B.popA a (B.pushA b (B.peekA a .done)))) l.length F (fun _ => 1)
    (fun i hi => by
      refine ⟨?_, ?_⟩
      · simp [F, full, List.head?_drop, hi]
      · have := Run.blk (B.popA a (B.pushA b (B.peekA a .done))) (F i)
        refine Run.reto this ?_
        simp only [F, Blk.run, B.popA, B.pushA, B.peekA]
        have hab' : b ≠ a := Ne.symm hab
        simp only [Function.update_self, Function.update_of_ne hab', ne_eq]
        obtain ⟨x, hx⟩ : ∃ x, l[i]? = some x := Option.isSome_iff_exists.mp (by simp [hi])
        have hd : l.drop i = x :: l.drop (i + 1) := by
          rw [List.drop_eq_getElem_cons (by omega)]
          simp [List.getElem?_eq_getElem (by omega : i < l.length)] at hx
          rw [← hx]
        simp only [hd, List.head?_cons, List.tail_cons, Option.getD_some]
        refine Prod.ext ?_ ?_
        · simp [Function.update_of_ne hab]
        · funext k
          rw [List.take_succ, List.getElem?_eq_getElem (by omega : i < l.length)]
          have hx' : l[i] = x := by
            rw [List.getElem?_eq_getElem (by omega : i < l.length)] at hx; exact Option.some.inj hx
          by_cases hk : k = b
          · subst hk; simp [hx', Function.update_apply, hab]
          · by_cases hka : k = a
            · subst hka; simp [hk]
            · simp [hk, hka])
    (by simp [F, full])
  have h1 := Run.blk (B.peekA a .done : BB n) (v, S)
  have h1' : Run (.blk (B.peekA a .done) : BP n) (v, S) (F 0) 1 := by
    refine Run.reto h1 ?_
    rw [hF0]; rfl
  have := Run.seq h1' key
  rw [hFn] at this
  refine Run.retime this ?_
  simp
  ring

/-- push `acc` onto every stack of `bs`. -/
def pushAll (bs : List (Fin n)) (b : BB n) : BB n := bs.foldr (fun k acc => B.pushA k acc) b

theorem run_pushAll (bs : List (Fin n)) (hbs : bs.Nodup) (b : BB n) (v : Option Bool) (S : BS n) :
    Blk.run (pushAll bs b) (v, S) =
      Blk.run b (v, fun k => if k ∈ bs then v.getD false :: S k else S k) := by
  induction bs generalizing S with
  | nil => simp [pushAll]
  | cons c bs ih =>
    rw [List.nodup_cons] at hbs
    show Blk.run (B.pushA c (pushAll bs b)) (v, S) = _
    simp only [B.pushA, Blk.run]
    rw [ih hbs.2]
    congr 2
    funext k
    by_cases hk : k = c
    · subst hk; simp [hbs.1]
    · by_cases hk2 : k ∈ bs <;> simp [hk, hk2, Function.update_apply]

/-- Pop all of `a`, pushing each symbol onto every stack in `bs`. -/
def moveTo (a : Fin n) (bs : List (Fin n)) : BP n :=
  .seq (.blk (B.peekA a .done))
    (.whil full (.blk (B.popA a (pushAll bs (B.peekA a .done)))))

/-- The stacks after `moveTo a bs`. -/
def moveToS (a : Fin n) (bs : List (Fin n)) (S : BS n) : BS n :=
  fun k => if k = a then [] else if k ∈ bs then (S a).reverse ++ S k else S k

theorem moveTo_run (a : Fin n) (bs : List (Fin n)) (ha : a ∉ bs) (hbs : bs.Nodup)
    (v : Option Bool) (S : BS n) :
    Run (moveTo a bs) (v, S) (none, moveToS a bs S) (2 * (S a).length + 2) := by
  obtain ⟨l, hl⟩ : ∃ l, S a = l := ⟨_, rfl⟩
  rw [hl]
  let G : ℕ → BS n := fun i k =>
    if k = a then l.drop i else if k ∈ bs then (l.take i).reverse ++ S k else S k
  let F : ℕ → Option Bool × BS n := fun i => ((l.drop i).head?, G i)
  have hG0 : G 0 = S := by
    funext k; by_cases hk : k = a
    · subst hk; simp [G, hl]
    · by_cases hk2 : k ∈ bs <;> simp [G, hk, hk2]
  have key := Run.whil_iter (c := full)
    (body := .blk (B.popA a (pushAll bs (B.peekA a .done)))) l.length F (fun _ => 1)
    (fun i hi => by
      refine ⟨by show full ((l.drop i).head?) = true
                 rw [List.head?_drop, List.getElem?_eq_getElem hi]; rfl, ?_⟩
      refine Run.reto (Run.blk _ (F i)) ?_
      have hx : l.drop i = l[i] :: l.drop (i + 1) := List.drop_eq_getElem_cons hi
      have hGa : G i a = l[i] :: l.drop (i + 1) := by
        show (if a = a then l.drop i else _) = _; rw [if_pos rfl, hx]
      simp only [F, Blk.run, B.popA]
      rw [hGa]
      simp only [List.head?_cons, List.tail_cons]
      rw [run_pushAll bs hbs]
      simp only [B.peekA, Blk.run, Option.getD_some]
      refine Prod.ext ?_ ?_
      · simp [ha, Function.update_apply]
      · funext k
        simp only [G, Function.update_apply]
        by_cases hk : k = a
        · subst hk; simp [ha]
        · by_cases hk2 : k ∈ bs
          · simp only [hk, hk2, if_false, if_true, List.take_add_one, List.getElem?_eq_getElem hi,
              Option.toList_some, List.reverse_append, List.reverse_singleton, List.singleton_append,
              List.cons_append, List.nil_append]
          · simp [hk, hk2])
    (by simp [F, full])
  have h1 : Run (.blk (B.peekA a .done) : BP n) (v, S) (F 0) 1 := by
    refine Run.reto (Run.blk _ _) ?_
    simp only [F, B.peekA, Blk.run, List.drop_zero, hG0, hl]
  refine Run.retime (Run.reto (Run.seq h1 key) ?_) ?_
  · simp only [F, G, List.drop_length, List.head?_nil, List.take_length]
    show _ = (none, fun k => if k = a then [] else if k ∈ bs then (S a).reverse ++ S k else S k)
    rw [hl]
  · simp; ring

theorem moveToS_apply (a : Fin n) (bs : List (Fin n)) (S : BS n) (k : Fin n) :
    moveToS a bs S k = if k = a then [] else if k ∈ bs then (S a).reverse ++ S k else S k := rfl

namespace LW
variable {α : Type} (q : α → Bool)

theorem len_le (l : List α) : (l.takeWhile q).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons x t ih => cases h : q x <;> simp [List.takeWhile_cons, h]; omega

theorem drop_len (l : List α) : l.drop (l.takeWhile q).length = l.dropWhile q := by
  induction l with
  | nil => simp
  | cons x t ih => cases h : q x <;> simp [List.takeWhile_cons, List.dropWhile_cons, h, ih]

theorem take_len (l : List α) : l.take (l.takeWhile q).length = l.takeWhile q := by
  induction l with
  | nil => simp
  | cons x t ih => cases h : q x <;> simp [List.takeWhile_cons, h, ih]

theorem sat (l : List α) : ∀ i (hi : i < (l.takeWhile q).length),
    ∃ hl : i < l.length, q (l[i]'hl) = true := by
  induction l with
  | nil => intro i hi; simp at hi
  | cons x t ih =>
    intro i hi
    cases h : q x
    · simp [List.takeWhile_cons, h] at hi
    · simp only [List.takeWhile_cons, h, ite_true, List.length_cons] at hi
      rcases i with _ | i
      · exact ⟨by simp, by simpa using h⟩
      · obtain ⟨hl, hq⟩ := ih i (by omega)
        exact ⟨by simp; omega, by simpa using hq⟩

theorem head_not (l : List α) (x : α) (h : (l.dropWhile q).head? = some x) : q x = false := by
  induction l with
  | nil => simp at h
  | cons y t ih =>
    cases hy : q y
    · simp [List.dropWhile_cons, hy] at h; subst h; exact hy
    · simp [List.dropWhile_cons, hy] at h; exact ih h

end LW

/-- Does the accumulator hold a symbol satisfying `q`? -/
def accSat (q : Bool → Bool) : Option Bool → Bool
  | some x => q x
  | none => false

/-- Pop from `a` while its top satisfies `q`, pushing each symbol onto every stack in `bs`. -/
def moveWhile (a : Fin n) (q : Bool → Bool) (bs : List (Fin n)) : BP n :=
  .seq (.blk (B.peekA a .done))
    (.whil (accSat q) (.blk (B.popA a (pushAll bs (B.peekA a .done)))))

/-- The stacks after `moveWhile a q bs`. -/
def moveWhileS (a : Fin n) (q : Bool → Bool) (bs : List (Fin n)) (S : BS n) : BS n :=
  fun k => if k = a then (S a).dropWhile q
    else if k ∈ bs then ((S a).takeWhile q).reverse ++ S k else S k

theorem moveWhile_run (a : Fin n) (q : Bool → Bool) (bs : List (Fin n)) (ha : a ∉ bs)
    (hbs : bs.Nodup) (v : Option Bool) (S : BS n) :
    Run (moveWhile a q bs) (v, S) (((S a).dropWhile q).head?, moveWhileS a q bs S)
      (2 * ((S a).takeWhile q).length + 2) := by
  obtain ⟨l, hl⟩ : ∃ l, S a = l := ⟨_, rfl⟩
  rw [hl]
  let N := (l.takeWhile q).length
  let G : ℕ → BS n := fun i k =>
    if k = a then l.drop i else if k ∈ bs then (l.take i).reverse ++ S k else S k
  let F : ℕ → Option Bool × BS n := fun i => ((l.drop i).head?, G i)
  have hG0 : G 0 = S := by
    funext k; by_cases hk : k = a
    · subst hk; simp [G, hl]
    · by_cases hk2 : k ∈ bs <;> simp [G, hk, hk2]
  have key := Run.whil_iter (c := accSat q)
    (body := .blk (B.popA a (pushAll bs (B.peekA a .done)))) N F (fun _ => 1)
    (fun i hi => by
      obtain ⟨hil, hq⟩ := LW.sat q l i hi
      have hx : l.drop i = l[i] :: l.drop (i + 1) := List.drop_eq_getElem_cons hil
      refine ⟨?_, ?_⟩
      · show accSat q ((l.drop i).head?) = true
        rw [hx]; exact hq
      refine Run.reto (Run.blk _ (F i)) ?_
      have hGa : G i a = l[i] :: l.drop (i + 1) := by
        show (if a = a then l.drop i else _) = _; rw [if_pos rfl, hx]
      simp only [F, Blk.run, B.popA]
      rw [hGa]
      simp only [List.head?_cons, List.tail_cons]
      rw [run_pushAll bs hbs]
      simp only [B.peekA, Blk.run, Option.getD_some]
      refine Prod.ext ?_ ?_
      · simp [ha, Function.update_apply]
      · funext k
        simp only [G, Function.update_apply]
        by_cases hk : k = a
        · subst hk; simp [ha]
        · by_cases hk2 : k ∈ bs
          · simp only [hk, hk2, ite_false, ite_true, List.take_add_one, List.getElem?_eq_getElem hil,
              Option.toList_some, List.reverse_append, List.reverse_singleton,
              List.cons_append, List.nil_append]
          · simp [hk, hk2])
    (by
      show accSat q ((l.drop N).head?) = false
      rw [LW.drop_len]
      cases h : (l.dropWhile q).head? with
      | none => rfl
      | some x => simpa [accSat] using LW.head_not q l x h)
  have h1 : Run (.blk (B.peekA a .done) : BP n) (v, S) (F 0) 1 := by
    refine Run.reto (Run.blk _ _) ?_
    simp only [F, B.peekA, Blk.run, List.drop_zero, hG0, hl]
  have hdrop : l.drop N = l.dropWhile q := LW.drop_len q l
  have htk : l.take N = l.takeWhile q := LW.take_len q l
  refine Run.retime (Run.reto (Run.seq h1 key) ?_) ?_
  · simp only [F, G, hdrop, htk]
    show _ = (_, fun k => if k = a then (S a).dropWhile q
      else if k ∈ bs then ((S a).takeWhile q).reverse ++ S k else S k)
    rw [hl]
  · simp [N]; ring

/-- push a constant onto every stack of `bs`. -/
def pushAllC (bs : List (Fin n)) (x : Bool) (b : BB n) : BB n :=
  bs.foldr (fun k acc => B.pushC k x acc) b

theorem run_pushAllC (bs : List (Fin n)) (hbs : bs.Nodup) (x : Bool) (b : BB n) (v : Option Bool)
    (S : BS n) :
    Blk.run (pushAllC bs x b) (v, S) = Blk.run b (v, fun k => if k ∈ bs then x :: S k else S k) := by
  induction bs generalizing S with
  | nil => simp [pushAllC]
  | cons c bs ih =>
    rw [List.nodup_cons] at hbs
    show Blk.run (B.pushC c x (pushAllC bs x b)) (v, S) = _
    simp only [B.pushC, Blk.run]
    rw [ih hbs.2]
    congr 2
    funext k
    by_cases hk : k = c
    · subst hk; simp [hbs.1]
    · by_cases hk2 : k ∈ bs <;> simp [hk, hk2, Function.update_apply]

/-- The pair encoding of a bit list (as in `encodeNat`, without the terminator). -/
def pairs (xs : List Bool) : List Bool := xs.flatMap fun b => [true, b]

@[simp] theorem pairs_nil : pairs [] = [] := rfl
@[simp] theorem pairs_cons (b : Bool) (xs : List Bool) : pairs (b :: xs) = true :: b :: pairs xs := rfl
theorem pairs_append (xs ys : List Bool) : pairs (xs ++ ys) = pairs xs ++ pairs ys := by
  simp [pairs, List.flatMap_append]
@[simp] theorem length_pairs (xs : List Bool) : (pairs xs).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp [ih]; ring

/-- Move a pair-encoded token (pairs, then the terminator `false`) from `a`, pushing each pair
onto the stacks `bs` (so they receive the pairs of the reversed bit list); the terminator is dropped. -/
def movePairs (a : Fin n) (bs : List (Fin n)) : BP n :=
  .seq (.blk (B.peekA a .done))
    (.seq (.whil (accSat id) (.blk (B.popA a (B.popA a (pushAll bs (pushAllC bs true (B.peekA a .done)))))))
      (.blk (B.popA a (B.clr .done))))

theorem movePairs_run (a : Fin n) (bs : List (Fin n)) (ha : a ∉ bs) (hbs : bs.Nodup)
    (xs rest : List Bool) (v : Option Bool) (S : BS n) (hS : S a = pairs xs ++ false :: rest) :
    Run (movePairs a bs) (v, S)
      (none, fun k => if k = a then rest else if k ∈ bs then pairs xs.reverse ++ S k else S k)
      (2 * xs.length + 3) := by
  let G : ℕ → BS n := fun i k =>
    if k = a then pairs (xs.drop i) ++ false :: rest
    else if k ∈ bs then pairs (xs.take i).reverse ++ S k else S k
  let F : ℕ → Option Bool × BS n := fun i => ((pairs (xs.drop i) ++ false :: rest).head?, G i)
  have hG0 : G 0 = S := by
    funext k; by_cases hk : k = a
    · subst hk; simp [G, hS]
    · by_cases hk2 : k ∈ bs <;> simp [G, hk, hk2]
  have key := Run.whil_iter (c := accSat id)
    (body := .blk (B.popA a (B.popA a (pushAll bs (pushAllC bs true (B.peekA a .done))))))
    xs.length F (fun _ => 1)
    (fun i hi => by
      have hx : xs.drop i = xs[i] :: xs.drop (i + 1) := List.drop_eq_getElem_cons hi
      refine ⟨?_, ?_⟩
      · show accSat id ((pairs (xs.drop i) ++ false :: rest).head?) = true
        rw [hx]; rfl
      refine Run.reto (Run.blk _ (F i)) ?_
      have hGa : G i a = true :: xs[i] :: (pairs (xs.drop (i + 1)) ++ false :: rest) := by
        show (if a = a then pairs (xs.drop i) ++ false :: rest else _) = _
        rw [if_pos rfl, hx]; rfl
      simp only [F, Blk.run, B.popA]
      rw [hGa]
      simp only [List.head?_cons, List.tail_cons, Function.update_self]
      rw [run_pushAll bs hbs, run_pushAllC bs hbs]
      simp only [B.peekA, Blk.run, Option.getD_some]
      refine Prod.ext ?_ ?_
      · simp [ha, Function.update_apply]
      · funext k
        simp only [G, Function.update_apply]
        by_cases hk : k = a
        · subst hk; simp [ha]
        · by_cases hk2 : k ∈ bs
          · simp only [hk, hk2, ite_false, ite_true, List.take_add_one, List.getElem?_eq_getElem hi,
              Option.toList_some, List.reverse_append, List.reverse_singleton, List.singleton_append,
              pairs_cons, List.cons_append, List.nil_append]
          · simp [hk, hk2])
    (by show accSat id ((pairs (xs.drop xs.length) ++ false :: rest).head?) = false; simp [accSat])
  have h1 : Run (.blk (B.peekA a .done) : BP n) (v, S) (F 0) 1 := by
    refine Run.reto (Run.blk _ _) ?_
    simp only [F, B.peekA, Blk.run, List.drop_zero, hG0, hS]
  have h3 := Run.blk (B.popA a (B.clr .done) : BB n) (F xs.length)
  refine Run.retime (Run.reto (Run.seq h1 (Run.seq key h3)) ?_) ?_
  · simp only [F, Blk.run, B.popA, B.clr, List.drop_length, pairs_nil, List.nil_append]
    refine Prod.ext rfl ?_
    funext k
    simp only [G, Function.update_apply, List.drop_length, pairs_nil, List.nil_append,
      List.take_length]
    by_cases hk : k = a
    · subst hk; simp
    · simp [hk]
  · simp; ring

/-- Copy a pair-encoded token (with terminator) from the top of `a` onto `b`, using `t`
(which ends as it started). -/
def copyNat (a b t : Fin n) : BP n :=
  .seq (.blk (B.pushC t false .done))
    (.seq (movePairs a [t])
      (.seq (.blk (B.pushC a false (B.pushC b false .done))) (movePairs t [a, b])))

theorem copyNat_run (a b t : Fin n) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
    (xs rest : List Bool) (v : Option Bool) (S : BS n) (hS : S a = pairs xs ++ false :: rest) :
    Run (copyNat a b t) (v, S)
      (none, fun k => if k = b then pairs xs ++ false :: S b else S k)
      (4 * xs.length + 8) := by
  have h1 := Run.blk (B.pushC t false .done : BB n) (v, S)
  simp only [B.pushC, Blk.run] at h1
  have h2 := movePairs_run a [t] (by simpa using hat) (by simp) xs rest v
    (Function.update S t (false :: S t)) (by rw [Function.update_of_ne hat]; exact hS)
  set S2 : BS n := fun k => if k = a then rest else if k ∈ [t] then pairs xs.reverse ++
    Function.update S t (false :: S t) k else Function.update S t (false :: S t) k with hS2
  have h3 := Run.blk (B.pushC a false (B.pushC b false .done) : BB n) (none, S2)
  simp only [B.pushC, Blk.run] at h3
  have hS3 : (Function.update (Function.update S2 a (false :: S2 a)) b
      (false :: Function.update S2 a (false :: S2 a) b)) t = pairs xs.reverse ++ false :: S t := by
    simp [Function.update_apply, hS2, hat.symm, hbt.symm, Ne.symm hat]
  have h4 := movePairs_run t [a, b] (by simp [hat.symm, hbt.symm, Ne.symm hat, Ne.symm hbt])
    (by simp [hab]) xs.reverse (S t) none _ hS3
  refine Run.retime (Run.reto (Run.seq h1 (Run.seq h2 (Run.seq h3 h4))) ?_) ?_
  · refine Prod.ext rfl ?_
    funext k
    by_cases hkt : k = t
    · subst hkt; simp [Ne.symm hbt]
    · by_cases hka : k = a
      · subst hka; simp [hS2, Function.update_apply, hab, hat, hS]
      · by_cases hkb : k = b
        · subst hkb; simp [hS2, Function.update_apply, hab, hbt, Ne.symm hab]
        · simp [hS2, Function.update_apply, hka, hkb, hkt]
  · simp; ring

end TMC
end


-- ==== PEqualNP.TMC.Wrap
section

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
end


-- ==== PEqualNP.TMC.AddBits
section

/-! Ripple-carry addition on little-endian `Nat.bits`. -/

namespace TMC.AddBits

/-- Ripple-carry addition of little-endian bit lists with carry-in `c`. -/
def addc : Bool → List Bool → List Bool → List Bool
  | c, [], [] => if c then [true] else []
  | c, x :: t, [] => (x != c) :: addc (x && c) t []
  | c, [], y :: u => (y != c) :: addc (y && c) [] u
  | c, x :: t, y :: u => (x != (y != c)) :: addc ((x && y) || (c && (x != y))) t u

theorem bits_pos (a : ℕ) (h : a ≠ 0) : Nat.bits a = (a % 2 == 1) :: Nat.bits (a / 2) := by
  have ha : a = Nat.bit (a % 2 == 1) (a / 2) := by
    rcases Nat.mod_two_eq_zero_or_one a with h2 | h2 <;> simp [Nat.bit, h2] <;> omega
  conv_lhs => rw [ha]
  rw [Nat.bits_append_bit]
  intro h0
  rcases Nat.mod_two_eq_zero_or_one a with h2 | h2 <;> simp [h2] <;> omega

/-- `Nat.bits a` as head bit and tail, valid also for `a = 0` in the form used by `addc`. -/
theorem bits_split (a : ℕ) : Nat.bits a = if a = 0 then [] else (a % 2 == 1) :: Nat.bits (a / 2) := by
  split_ifs with h
  · subst h; rfl
  · exact bits_pos a h

theorem bits0 : Nat.bits 0 = [] := rfl

/-- One step of `addc` on `Nat.bits`. -/
theorem addc_step (a b : ℕ) (c : Bool) (h : ¬ (a = 0 ∧ b = 0)) :
    addc c (Nat.bits a) (Nat.bits b) =
      ((a % 2 == 1) != ((b % 2 == 1) != c)) ::
        addc ((a % 2 == 1 && b % 2 == 1) || (c && ((a % 2 == 1) != (b % 2 == 1))))
          (Nat.bits (a / 2)) (Nat.bits (b / 2)) := by
  by_cases a0 : a = 0
  · have b0 : b ≠ 0 := by tauto
    subst a0
    rw [bits_pos b b0]
    simp only [Nat.zero_mod, Nat.zero_div, bits0, addc]
    cases c <;> cases (b % 2 == 1) <;> simp [addc]
  · by_cases b0 : b = 0
    · subst b0
      rw [bits_pos a a0]
      simp only [Nat.zero_mod, Nat.zero_div, bits0, addc]
      cases c <;> cases (a % 2 == 1) <;> simp [addc]
    · rw [bits_pos a a0, bits_pos b b0, addc]

theorem bits_add : ∀ N a b (c : Bool), a + b ≤ N →
    Nat.bits (a + b + c.toNat) = addc c (Nat.bits a) (Nat.bits b) := by
  intro N
  induction N with
  | zero =>
    intro a b c h
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    cases c <;> simp [addc]
  | succ N ih =>
    intro a b c h
    by_cases h0 : a = 0 ∧ b = 0
    · obtain ⟨rfl, rfl⟩ := h0; cases c <;> simp [addc]
    have hs : a + b + c.toNat ≠ 0 := by omega
    rw [bits_pos _ hs, addc_step a b c h0,
      ← ih (a / 2) (b / 2) _ (by omega)]
    clear ih
    congr 1
    · rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
      cases c <;> simp [ha, hb] <;> omega
    · congr 1
      rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
      cases c <;> simp [ha, hb] <;> omega

/-- Addition with no carry-in. -/
theorem bits_add' (a b : ℕ) : Nat.bits (a + b) = addc false (Nat.bits a) (Nat.bits b) := by
  simpa using bits_add (a + b) a b false le_rfl

end TMC.AddBits
end


-- ==== PEqualNP.Defs.CircuitLowerBounds
section

/-!
# Boolean circuits and nonuniform classes

The ruling behind this file is `CircuitLowerBounds/README.md`. The pinned Mathlib has no
Boolean circuits, so they are defined here, as straight-line programs.

A circuit on an input string `x` has wires numbered from `0`. Wires `0` to `x.length - 1`
carry the input bits. Each gate, in order, adds one wire: its operation applied to the values
of the wires it names. A gate can only see wires that exist when it is evaluated (inputs and
earlier gates), so a circuit is acyclic by construction. A wire index that does not exist
yet reads `false`. The value of the circuit is the value of its output wire.

Gates have unbounded fan-in. A class that wants fan-in two says so (`SIZE`).
-/

namespace PEqualNP.CircuitLowerBounds

/-- The operation of a gate. -/
inductive GateOp where
  /-- AND of all inputs (`true` on no inputs). -/
  | and
  /-- OR of all inputs (`false` on no inputs). -/
  | or
  /-- NOT of the first input. Further inputs are ignored; on no inputs it is `true`. -/
  | not
  /-- MOD `m`: `true` exactly when the number of true inputs is divisible by `m`. -/
  | mod (m : ℕ)
  /-- MAJORITY: `true` exactly when at least half of the inputs are true. -/
  | maj

/-- The value of a gate operation on the list of its input values. -/
def GateOp.eval : GateOp → List Bool → Bool
  | GateOp.and, l => l.all id
  | GateOp.or, l => l.any id
  | GateOp.not, l => !(l.headD false)
  | GateOp.mod m, l => decide (l.count true % m = 0)
  | GateOp.maj, l => decide (l.length ≤ 2 * l.count true)

/-- A gate: an operation and the wires it reads, in order, repetitions allowed. -/
structure Gate where
  /-- The operation. -/
  op : GateOp
  /-- The indices of the wires it reads. -/
  inputs : List ℕ

/-- A circuit: its gates in evaluation order and the index of its output wire. -/
structure Circuit where
  /-- The gates. Gate number `j` (from `0`) produces wire `(input length) + j`. -/
  gates : List Gate
  /-- The index of the output wire. -/
  output : ℕ

/-- The values of all wires of `C` on input `x`: the bits of `x`, then one value per gate. -/
def Circuit.wires (C : Circuit) (x : List Bool) : List Bool :=
  C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

/-- The value of `C` on input `x`: the value of its output wire (`false` if there is none). -/
def Circuit.eval (C : Circuit) (x : List Bool) : Bool :=
  (C.wires x).getD C.output false

/-- The size of a circuit: its number of gates. Input wires are not counted. -/
def Circuit.size (C : Circuit) : ℕ :=
  C.gates.length

/-- The depth of every wire of `C` on `n` inputs: an input wire has depth `0`, and a gate has
depth one more than the largest depth among the wires it reads (a wire that does not exist
counts as depth `0`). Every gate counts, NOT gates included. -/
def Circuit.depths (C : Circuit) (n : ℕ) : List ℕ :=
  C.gates.foldl (fun d g => d ++ [(g.inputs.map fun i => d.getD i 0).foldr max 0 + 1])
    (List.replicate n 0)

/-- The depth of `C` on `n` inputs: the depth of its output wire. -/
def Circuit.depth (C : Circuit) (n : ℕ) : ℕ :=
  (C.depths n).getD C.output 0

/-- `C` decides `L` on inputs of length `n`. -/
def Circuit.Decides (C : Circuit) (L : Language Bool) (n : ℕ) : Prop :=
  ∀ x : List Bool, x.length = n → (C.eval x = true ↔ x ∈ L)

/-- SIZE(s): the languages decided, at every input length `n`, by a circuit of AND, OR and NOT
gates of fan-in at most two with at most `s n` gates. One circuit per length, no uniformity. -/
def SIZE (s : ℕ → ℕ) : Set (Language Bool) :=
  {L | ∀ n, ∃ C : Circuit,
    (∀ g ∈ C.gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
      g.inputs.length ≤ 2) ∧
    C.size ≤ s n ∧ C.Decides L n}

/-- P/poly: the languages with circuits of polynomial size. -/
def PPoly : Set (Language Bool) :=
  {L | ∃ p : Polynomial ℕ, L ∈ SIZE fun n => p.eval n}

/-- The languages decided, at every input length `n`, by a circuit with gates from the basis
`B`, of unbounded fan-in, with at most `s n` gates, each reading at most `s n` wires, and of
depth at most `d`. -/
def SizeDepth (B : Set GateOp) (s : ℕ → ℕ) (d : ℕ) : Set (Language Bool) :=
  {L | ∀ n, ∃ C : Circuit,
    (∀ g ∈ C.gates, g.op ∈ B ∧ g.inputs.length ≤ s n) ∧
    C.size ≤ s n ∧ C.depth n ≤ d ∧ C.Decides L n}

/-- AC0: polynomial size, constant depth, unbounded fan-in AND, OR and NOT gates. -/
def AC0 : Set (Language Bool) :=
  {L | ∃ (p : Polynomial ℕ) (d : ℕ),
    L ∈ SizeDepth {GateOp.and, GateOp.or, GateOp.not} (fun n => p.eval n) d}

/-- AC0[m]: AC0 with MOD `m` gates as well, for one fixed `m`. -/
def AC0Mod (m : ℕ) : Set (Language Bool) :=
  {L | ∃ (p : Polynomial ℕ) (d : ℕ),
    L ∈ SizeDepth {GateOp.and, GateOp.or, GateOp.not, GateOp.mod m} (fun n => p.eval n) d}

/-- ACC0: the union of AC0[m] over all `m`. -/
def ACC0 : Set (Language Bool) :=
  {L | ∃ m : ℕ, L ∈ AC0Mod m}

/-- TC0: polynomial size, constant depth, unbounded fan-in AND, OR, NOT and MAJORITY gates. -/
def TC0 : Set (Language Bool) :=
  {L | ∃ (p : Polynomial ℕ) (d : ℕ),
    L ∈ SizeDepth {GateOp.and, GateOp.or, GateOp.not, GateOp.maj} (fun n => p.eval n) d}

/-- Depth-two threshold circuits (a threshold gate of threshold gates, THR of THR) with at
most `s n` bottom gates and integer weights of any magnitude. At length `n` there are `k`
bottom gates; gate `j` is true on `x` when the weighted sum of the input bits, with weights
`w j`, is at least `t j`; the circuit is true when the weighted sum of the bottom gates, with
weights `a`, is at least `t0`. Negative weights give negations, so no NOT gate is needed. -/
def THRTHR (s : ℕ → ℕ) : Set (Language Bool) :=
  {L | ∀ n : ℕ, ∃ (k : ℕ) (w : Fin k → Fin n → ℤ) (t : Fin k → ℤ) (a : Fin k → ℤ) (t0 : ℤ),
    k ≤ s n ∧ ∀ x : Fin n → Bool, (List.ofFn x ∈ L ↔
      t0 ≤ ∑ j : Fin k, a j *
        (if t j ≤ ∑ i : Fin n, w j i * (if x i = true then 1 else 0) then 1 else 0))}

/-! ## Depth-two threshold circuits as data, and their satisfiability problem -/

/-- A depth-two threshold circuit as data. Each bottom gate is a triple: the weights of the
input bits (in order), the gate's threshold, and the gate's weight at the top gate. `top` is
the threshold of the top gate. -/
structure ThrCircuit where
  /-- The bottom gates: input weights, threshold, weight at the top gate. -/
  gates : List (List ℤ × ℤ × ℤ)
  /-- The threshold of the top gate. -/
  top : ℤ

/-- The number of inputs: the length of the longest weight list. -/
def ThrCircuit.inputs (c : ThrCircuit) : ℕ :=
  (c.gates.map fun g => g.1.length).foldr max 0

/-- The value on `x`: a bottom gate is true when the sum of its weights at the true positions
of `x` reaches its threshold (a position without a weight, or without an input bit, counts
`0`); the circuit is true when the sum of the top weights of the true gates reaches `top`. -/
def ThrCircuit.eval (c : ThrCircuit) (x : List Bool) : Bool :=
  decide (c.top ≤ (c.gates.map fun g =>
    g.2.2 * (if g.2.1 ≤ ((g.1.zip x).map fun p => if p.2 = true then p.1 else 0).sum
      then 1 else 0)).sum)

/-- Some input of the right length makes the circuit true. -/
def ThrCircuit.Satisfiable (c : ThrCircuit) : Prop :=
  ∃ x : List Bool, x.length = c.inputs ∧ c.eval x = true

/-- A natural number in binary, self-delimiting: each bit is preceded by `true`, and `false`
ends the number. -/
def encodeNat (m : ℕ) : List Bool :=
  (Nat.bits m).flatMap (fun b => [true, b]) ++ [false]

/-- An integer: a sign bit (`true` for negative), then its absolute value. -/
def encodeInt (z : ℤ) : List Bool :=
  decide (z < 0) :: encodeNat z.natAbs

/-- A list, self-delimiting: each element is preceded by `true`, and `false` ends the list. -/
def encodeList {α : Type} (e : α → List Bool) (l : List α) : List Bool :=
  l.flatMap (fun a => true :: e a) ++ [false]

/-- A depth-two threshold circuit as a binary string, of length linear in the number of bits
of its weights and thresholds. -/
def encodeThr (c : ThrCircuit) : List Bool :=
  encodeList (fun g => encodeList encodeInt g.1 ++ encodeInt g.2.1 ++ encodeInt g.2.2) c.gates
    ++ encodeInt c.top

/-- The set `S` is decided by one machine that, on each `a`, halts with the answer within
`T a` steps. Unlike `PEqualNP.Library.DecidableInTime`, the bound may depend on the input
itself and not only on the length of its encoding. -/
def DecidableWithin {α : Type} (ea : α → List Bool) (S : Set α) (T : α → ℕ) : Prop :=
  ∃ (f : α → Bool) (c : Turing.TM2ComputableAux Bool Bool), (∀ a, a ∈ S ↔ f a = true) ∧
    ∀ a, Nonempty (Turing.TM2OutputsInTime c.tm ((ea a).map c.inputAlphabet.invFun)
      (some ((Computability.encodeBool (f a)).map c.outputAlphabet.invFun)) (T a))

/-- The number of inputs of the right length on which the circuit is true. -/
def ThrCircuit.satCount (c : ThrCircuit) : ℕ :=
  Fintype.card {x : Fin c.inputs → Bool // c.eval (List.ofFn x) = true}

/-- The function `g` is computed by one machine that, on each `a`, halts with the encoding of
`g a` within `T a` steps. The function version of `DecidableWithin`. -/
def ComputableWithin {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (g : α → β)
    (T : α → ℕ) : Prop :=
  ∃ c : Turing.TM2ComputableAux Bool Bool,
    ∀ a, Nonempty (Turing.TM2OutputsInTime c.tm ((ea a).map c.inputAlphabet.invFun)
      (some ((eb (g a)).map c.outputAlphabet.invFun)) (T a))

end PEqualNP.CircuitLowerBounds
end


-- ==== PEqualNP.TMC.Add
section

/-! Binary addition of two `encodeNat` numbers by a TMC program. -/

namespace TMC.Add
open TMC Prog TMC.AddBits

/-! ### The arithmetic, one position at a time (missing bits read as `false`) -/

def hd0 (l : List Bool) : Bool := l.headD false
def maj (x y c : Bool) : Bool := (x && y) || (c && (x != y))
def sbit (x y c : Bool) : Bool := x != (y != c)

theorem addc_unfold (c : Bool) (A B : List Bool) (h : A ≠ [] ∨ B ≠ []) :
    addc c A B = sbit (hd0 A) (hd0 B) c :: addc (maj (hd0 A) (hd0 B) c) A.tail B.tail := by
  rcases A with _ | ⟨x, t⟩ <;> rcases B with _ | ⟨y, u⟩
  · simp at h
  · cases c <;> cases y <;> simp [addc, sbit, maj, hd0]
  · cases c <;> cases x <;> simp [addc, sbit, maj, hd0]
  · simp [addc, sbit, maj, hd0]

/-- The carry before position `i`. -/
def cs (c : Bool) (A B : List Bool) : ℕ → Bool
  | 0 => c
  | i + 1 => maj (hd0 (A.drop i)) (hd0 (B.drop i)) (cs c A B i)

/-- The sum bit at position `i`. -/
def ob (c : Bool) (A B : List Bool) (i : ℕ) : Bool :=
  sbit (hd0 (A.drop i)) (hd0 (B.drop i)) (cs c A B i)

theorem addc_prefix (c : Bool) (A B : List Bool) :
    ∀ i, i ≤ max A.length B.length →
    addc c A B = (List.range i).map (ob c A B) ++ addc (cs c A B i) (A.drop i) (B.drop i) := by
  intro i
  induction i with
  | zero => intro _; simp [cs]
  | succ i ih =>
    intro hi
    rw [ih (by omega), addc_unfold _ _ _ (by
      by_cases hA : i < A.length
      · left; simp; omega
      · right; simp; omega)]
    simp [List.range_succ, ob, cs, List.tail_drop]

/-! ### The program (stacks: 0 input, 1 output, 2 temp, 3 A, 4 carry, 5 reversed result) -/

def mk (s0 s1 s2 s3 s4 s5 : List Bool) : BS 6 := ![s0, s1, s2, s3, s4, s5]

theorem mk_ext {S : BS 6} {s0 s1 s2 s3 s4 s5 : List Bool} (h0 : S 0 = s0) (h1 : S 1 = s1)
    (h2 : S 2 = s2) (h3 : S 3 = s3) (h4 : S 4 = s4) (h5 : S 5 = s5) : S = mk s0 s1 s2 s3 s4 s5 := by
  funext k; fin_cases k <;> simp [mk, h0, h1, h2, h3, h4, h5]

/-- Read the next bit of a pair token on `a` (`false`, without popping, at its terminator). -/
def withTok (a : Fin 6) (k : Bool → BB 6) : BB 6 :=
  B.peekA a (.branch (accSat id) (B.popA a (B.popA a (.branch (accSat id) (k true) (k false))))
    (k false))

/-- Read (and clear) the carry on stack 4. -/
def withCarry (k : Bool → BB 6) : BB 6 :=
  B.peekA 4 (.branch (accSat id) (B.popA 4 (k true)) (k false))

/-- After a step: the accumulator says whether either token goes on. -/
def cont : BB 6 := B.peekA 3 (.branch (accSat id) .done (B.peekA 0 .done))

def leaf (x y c : Bool) : BB 6 :=
  B.pushC 5 true (B.pushC 5 (sbit x y c) (if maj x y c then B.pushC 4 true cont else cont))

def body : BB 6 := withTok 3 fun x => withTok 0 fun y => withCarry fun c => leaf x y c

def cst (c : Bool) : List Bool := if c then [true] else []

def accOf (A B : List Bool) : Option Bool := if A ≠ [] ∨ B ≠ [] then some true else some false

theorem cont_run (A B : List Bool) (v : Option Bool) (s1 s2 s4 s5 : List Bool) {R : List Bool} :
    Blk.run cont (v, mk (pairs B ++ false :: R) s1 s2 (pairs A ++ [false]) s4 s5) =
      (accOf A B, mk (pairs B ++ false :: R) s1 s2 (pairs A ++ [false]) s4 s5) := by
  rcases A with _ | ⟨x, t⟩ <;> rcases B with _ | ⟨y, u⟩ <;>
    simp [cont, Blk.run, B.peekA, accSat, accOf, mk]

theorem body_run (A B : List Bool) (c : Bool) (P : List Bool) (h : A ≠ [] ∨ B ≠ [])
    (v : Option Bool) :
    Blk.run body (v, mk (pairs B ++ [false]) [] [] (pairs A ++ [false]) (cst c) P) =
      (accOf A.tail B.tail, mk (pairs B.tail ++ [false]) [] [] (pairs A.tail ++ [false])
        (cst (maj (hd0 A) (hd0 B) c)) (sbit (hd0 A) (hd0 B) c :: true :: P)) := by
  rcases A with _ | ⟨x, t⟩ <;> rcases B with _ | ⟨y, u⟩
  · simp at h
  all_goals
    simp only [body, withTok, withCarry, B.peekA, B.popA, Blk.run, mk, pairs_cons,
      List.cons_append, List.nil_append, pairs_nil, List.head?_cons, accSat, id, cond_true,
      cond_false, Function.update_apply, List.tail_cons, hd0, List.headD_cons, List.headD_nil,
      List.tail_nil]
    cases c <;> (try cases x) <;> (try cases y) <;>
      simp [cst, leaf, maj, sbit, B.pushC, Blk.run, Function.update_apply, cont_run, cont,
        B.peekA, accSat, accOf, mk] <;>
      (try constructor) <;>
      (try (funext k; fin_cases k <;> simp [Function.update_apply])) <;>
      ((try cases t) <;> (try cases u) <;> (try simp [pairs])) <;>
      (funext k; fin_cases k <;> simp [Function.update_apply])

/-- The reversed output prefix after `i` steps. -/
def outP (c : Bool) (A B : List Bool) (i : ℕ) : List Bool :=
  (pairs ((List.range i).map (ob c A B))).reverse

theorem outP_succ (c : Bool) (A B : List Bool) (i : ℕ) :
    outP c A B (i + 1) = ob c A B i :: true :: outP c A B i := by
  simp [outP, List.range_succ, pairs_append, pairs]

theorem loop_run (A B : List Bool) (c : Bool) :
    Run (.whil (accSat id) (.blk body) : BP 6)
      (accOf A B, mk (pairs B ++ [false]) [] [] (pairs A ++ [false]) (cst c) [])
      (some false, mk [false] [] [] [false] (cst (cs c A B (max A.length B.length)))
        (outP c A B (max A.length B.length)))
      ((∑ i ∈ Finset.range (max A.length B.length), (1 + 1)) + 1) := by
  let N := max A.length B.length
  let F : ℕ → Option Bool × BS 6 := fun i =>
    (accOf (A.drop i) (B.drop i), mk (pairs (B.drop i) ++ [false]) [] [] (pairs (A.drop i) ++ [false])
      (cst (cs c A B i)) (outP c A B i))
  have key := Run.whil_iter (c := accSat id) (body := .blk body) N F (fun _ => 1)
    (fun i hi => by
      have hne : A.drop i ≠ [] ∨ B.drop i ≠ [] := by
        by_cases hA : i < A.length
        · left; simp; omega
        · right; simp; omega
      have h' : i < A.length ∨ i < B.length := by simp only [N] at hi; omega
      refine ⟨by simp [F, accOf, accSat, h'], ?_⟩
      refine Run.reto (Run.blk _ (F i)) ?_
      simp only [F]
      rw [body_run _ _ _ _ hne, List.tail_drop, List.tail_drop, outP_succ]
      rfl)
    (by simp [F, N, accOf, accSat])
  have h0 : F 0 = (accOf A B, mk (pairs B ++ [false]) [] [] (pairs A ++ [false]) (cst c) []) := by
    simp [F, cs, outP]
  rw [← h0]
  refine Run.reto key ?_
  have hA : A.drop N = [] := List.drop_eq_nil_of_le (le_max_left _ _)
  have hB : B.drop N = [] := List.drop_eq_nil_of_le (le_max_right _ _)
  simp only [F, hA, hB]
  exact Prod.ext (by simp [accOf]) (by simp [N])

def tailB : BB 6 := B.popA 3 (B.popA 0 (B.pushC 1 false .done))
def finB : BB 6 := withCarry fun c => if c then B.pushC 5 true (B.pushC 5 true tailB) else tailB

theorem finB_run (c : Bool) (P : List Bool) :
    Blk.run finB (some false, mk [false] [] [] [false] (cst c) P) =
      (some false, mk [] [false] [] [] [] (if c then true :: true :: P else P)) := by
  cases c <;> simp [finB, withCarry, tailB, cst, Blk.run, B.peekA, B.popA, B.pushC, accSat, mk] <;>
    (funext k; fin_cases k <;> simp [Function.update_apply])

def prog : BP 6 :=
  .seq (.blk (B.pushC 2 false .done)) (.seq (movePairs 0 [2]) (.seq (.blk (B.pushC 3 false .done))
    (.seq (movePairs 2 [3]) (.seq (.blk cont) (.seq (.whil (accSat id) (.blk body))
      (.seq (.blk finB) (moveTo 5 [1])))))))

theorem initS_mk (s : List Bool) : Prog.initS (Γ := fun _ : Fin 6 => Bool) 0 s = mk s [] [] [] [] [] := by
  funext k; fin_cases k <;> simp [Prog.initS, mk]

theorem initS_mk1 (s : List Bool) : Prog.initS (Γ := fun _ : Fin 6 => Bool) 1 s = mk [] s [] [] [] [] := by
  funext k; fin_cases k <;> simp [Prog.initS, mk]

theorem prog_run (A B : List Bool) :
    ∃ t, t ≤ 4 * A.length + 6 * max A.length B.length + 20 ∧
    Run prog (none, mk (pairs A ++ false :: (pairs B ++ [false])) [] [] [] [] [])
      (none, mk [] (pairs (addc false A B) ++ [false]) [] [] [] []) t := by
  have h1 := Run.blk (TMC.B.pushC 2 false .done : BB 6) (none, mk (pairs A ++ false :: (pairs B ++ [false])) [] [] [] [] [])
  have e1 : Blk.run (TMC.B.pushC 2 false .done : BB 6) (none, mk (pairs A ++ false :: (pairs B ++ [false])) [] [] [] [] []) =
      (none, mk (pairs A ++ false :: (pairs B ++ [false])) [] [false] [] [] []) := by
    simp only [TMC.B.pushC, Blk.run]; congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e1] at h1
  have h2 := movePairs_run (0 : Fin 6) [2] (by simp) (by simp) A (pairs B ++ [false]) none
    (mk (pairs A ++ false :: (pairs B ++ [false])) [] [false] [] [] []) (by simp [mk])
  have e2 : (fun k => if k = (0 : Fin 6) then pairs B ++ [false] else if k ∈ [(2 : Fin 6)] then
      pairs A.reverse ++ mk (pairs A ++ false :: (pairs B ++ [false])) [] [false] [] [] [] k
      else mk (pairs A ++ false :: (pairs B ++ [false])) [] [false] [] [] [] k) =
      mk (pairs B ++ [false]) [] (pairs A.reverse ++ [false]) [] [] [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e2] at h2
  have h3 := Run.blk (TMC.B.pushC 3 false .done : BB 6) (none, mk (pairs B ++ [false]) [] (pairs A.reverse ++ [false]) [] [] [])
  have e3 : Blk.run (TMC.B.pushC 3 false .done : BB 6) (none, mk (pairs B ++ [false]) [] (pairs A.reverse ++ [false]) [] [] []) =
      (none, mk (pairs B ++ [false]) [] (pairs A.reverse ++ [false]) [false] [] []) := by
    simp only [TMC.B.pushC, Blk.run]; congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e3] at h3
  have h4 := movePairs_run (2 : Fin 6) [3] (by simp) (by simp) A.reverse [] none
    (mk (pairs B ++ [false]) [] (pairs A.reverse ++ [false]) [false] [] []) (by simp [mk])
  have e4 : (fun k => if k = (2 : Fin 6) then ([] : List Bool) else if k ∈ [(3 : Fin 6)] then
      pairs A.reverse.reverse ++ mk (pairs B ++ [false]) [] (pairs A.reverse ++ [false]) [false] [] [] k
      else mk (pairs B ++ [false]) [] (pairs A.reverse ++ [false]) [false] [] [] k) =
      mk (pairs B ++ [false]) [] [] (pairs A ++ [false]) [] [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e4] at h4
  have h5 := Run.blk cont (none, mk (pairs B ++ [false]) [] [] (pairs A ++ [false]) [] [])
  rw [cont_run A B none [] [] [] []] at h5
  have h6 := loop_run A B false
  rw [show cst false = [] from rfl] at h6
  have h7 := Run.blk finB (some false, mk [false] [] [] [false] (cst (cs false A B (max A.length B.length)))
    (outP false A B (max A.length B.length)))
  rw [finB_run] at h7
  set P' := if cs false A B (max A.length B.length) = true then
    true :: true :: outP false A B (max A.length B.length) else outP false A B (max A.length B.length) with hP'
  have h8 := moveTo_run (5 : Fin 6) [1] (by simp) (by simp) (some false) (mk [] [false] [] [] [] P')
  refine ⟨_, ?_, Run.seq h1 (Run.seq h2 (Run.seq h3 (Run.seq h4 (Run.seq h5 (Run.seq h6
    (Run.seq h7 (Run.reto h8 ?_)))))))⟩
  · have hlen : P'.length ≤ 2 * max A.length B.length + 2 := by
      rw [hP']; split_ifs <;> simp [outP]
    simp only [mk, List.length_reverse,
      Finset.sum_const, Finset.card_range, smul_eq_mul] at *
    simp at hlen ⊢
    omega
  · have hadd := addc_prefix false A B (max A.length B.length) le_rfl
    simp only [List.drop_eq_nil_of_le (le_max_left A.length B.length),
      List.drop_eq_nil_of_le (le_max_right A.length B.length)] at hadd
    refine Prod.ext rfl ?_
    funext k
    fin_cases k <;> simp [moveToS, mk, hadd, hP', outP] <;>
      cases cs false A B (max A.length B.length) <;> simp [addc, pairs_append, pairs]

/-- Addition is polynomial-time on concatenated `encodeNat` codes. -/
theorem add_polyTime : PEqualNP.Library.ComputableInPolyTime
    (fun p : ℕ × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.1 ++ PEqualNP.CircuitLowerBounds.encodeNat p.2)
    PEqualNP.CircuitLowerBounds.encodeNat (fun p => p.1 + p.2) := by
  refine computableInPolyTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ prog 0 1 none
    (Equiv.refl _) (Equiv.refl _) (Polynomial.C 10 * Polynomial.X + Polynomial.C 30) (fun p => ?_)
  obtain ⟨t, ht, hr⟩ := prog_run (Nat.bits p.1) (Nat.bits p.2)
  refine ⟨t, ?_, ?_⟩
  · simp [PEqualNP.CircuitLowerBounds.encodeNat, pairs] at ht ⊢
    have : (pairs (Nat.bits p.1)).length = 2 * (Nat.bits p.1).length := length_pairs _
    simp [pairs] at this
    omega
  · simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1]
    rw [show PEqualNP.CircuitLowerBounds.encodeNat (p.1 + p.2) =
      pairs (addc false (Nat.bits p.1) (Nat.bits p.2)) ++ [false] by
      rw [← bits_add']; rfl]
    convert hr using 3
    simp [PEqualNP.CircuitLowerBounds.encodeNat, pairs]

/-- `add_polyTime` with its step bound `10 n + 30` kept explicit. -/
theorem add_time : PEqualNP.Library.ComputableInTime
    (fun p : ℕ × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.1 ++ PEqualNP.CircuitLowerBounds.encodeNat p.2)
    PEqualNP.CircuitLowerBounds.encodeNat (fun p => p.1 + p.2) (fun n => 10 * n + 30) := by
  refine computableInTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ prog 0 1 none
    (Equiv.refl _) (Equiv.refl _) (fun n => 10 * n + 30) (fun p => ?_)
  obtain ⟨t, ht, hr⟩ := prog_run (Nat.bits p.1) (Nat.bits p.2)
  refine ⟨t, ?_, ?_⟩
  · simp [PEqualNP.CircuitLowerBounds.encodeNat, pairs] at ht ⊢
    have : (pairs (Nat.bits p.1)).length = 2 * (Nat.bits p.1).length := length_pairs _
    simp [pairs] at this
    omega
  · simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1]
    rw [show PEqualNP.CircuitLowerBounds.encodeNat (p.1 + p.2) =
      pairs (addc false (Nat.bits p.1) (Nat.bits p.2)) ++ [false] by
      rw [← bits_add']; rfl]
    convert hr using 3
    simp [PEqualNP.CircuitLowerBounds.encodeNat, pairs]

end TMC.Add

#print axioms TMC.Add.add_polyTime
end


-- ==== PEqualNP.TMC.ZipNat
section

/-! A two-input lockstep transducer over `encodeNat a ++ encodeNat b` (one state bit). -/

namespace TMC.ZipNat
open TMC Prog TMC.Add

variable (stp : Bool → Bool → Bool → Bool) (out : Bool → Bool → Bool → List Bool)
  (fin : Bool → List Bool)

/-- push a fixed list (its last element ends on top). -/
def pushL (a : Fin 6) : List Bool → BB 6 → BB 6
  | [], b => b
  | x :: l, b => TMC.B.pushC a x (pushL a l b)

theorem run_pushL (a : Fin 6) (l : List Bool) (b : BB 6) (v : Option Bool) (S : BS 6) :
    Blk.run (pushL a l b) (v, S) = Blk.run b (v, Function.update S a (l.reverse ++ S a)) := by
  induction l generalizing S with
  | nil => simp [pushL]
  | cons x l ih =>
    simp only [pushL, TMC.B.pushC, Blk.run]
    rw [ih]
    congr 2
    funext k
    by_cases hk : k = a
    · subst hk; simp
    · simp [Function.update_apply, hk]

def leafZ (x y c : Bool) : BB 6 :=
  pushL 5 (out c x y) (if stp c x y then TMC.B.pushC 4 true cont else cont)

def bodyZ : BB 6 := withTok 3 fun x => withTok 0 fun y => withCarry fun c => leafZ stp out x y c

/-- state before position `i`. -/
def st (A B : List Bool) : ℕ → Bool
  | 0 => false
  | i + 1 => stp (st A B i) (hd0 (A.drop i)) (hd0 (B.drop i))

/-- output of position `i`. -/
def oz (A B : List Bool) (i : ℕ) : List Bool := out (st stp A B i) (hd0 (A.drop i)) (hd0 (B.drop i))

/-- The reversed output after `i` steps. -/
def outZ (A B : List Bool) (i : ℕ) : List Bool := ((List.range i).flatMap (oz stp out A B)).reverse

theorem outZ_succ (A B : List Bool) (i : ℕ) :
    outZ stp out A B (i + 1) = (oz stp out A B i).reverse ++ outZ stp out A B i := by
  simp [outZ, List.range_succ, List.flatMap_append]

theorem leafZ_run (x y c : Bool) (A B : List Bool) {R : List Bool} (s4 P : List Bool) (v : Option Bool)
    (h4 : s4 = []) :
    Blk.run (leafZ stp out x y c) (v, mk (pairs B ++ false :: R) [] [] (pairs A ++ [false]) s4 P) =
      (accOf A B, mk (pairs B ++ false :: R) [] [] (pairs A ++ [false]) (cst (stp c x y))
        ((out c x y).reverse ++ P)) := by
  subst h4
  simp only [leafZ, run_pushL]
  have e : Function.update (mk (pairs B ++ false :: R) [] [] (pairs A ++ [false]) [] P) 5
      ((out c x y).reverse ++ mk (pairs B ++ false :: R) [] [] (pairs A ++ [false]) [] P 5) =
      mk (pairs B ++ false :: R) [] [] (pairs A ++ [false]) [] ((out c x y).reverse ++ P) := by
    funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e]
  cases hs : stp c x y
  · simp only [ite_false, Bool.false_eq_true]
    rw [cont_run]; rfl
  · simp only [ite_true, TMC.B.pushC, Blk.run]
    have e2 : Function.update (mk (pairs B ++ false :: R) [] [] (pairs A ++ [false]) [] ((out c x y).reverse ++ P)) 4
        (true :: mk (pairs B ++ false :: R) [] [] (pairs A ++ [false]) [] ((out c x y).reverse ++ P) 4) =
        mk (pairs B ++ false :: R) [] [] (pairs A ++ [false]) [true] ((out c x y).reverse ++ P) := by
      funext k; fin_cases k <;> simp [Function.update_apply, mk]
    rw [e2, cont_run]; rfl

theorem bodyZ_run (A B : List Bool) {R : List Bool} (c : Bool) (P : List Bool) (h : A ≠ [] ∨ B ≠ [])
    (v : Option Bool) :
    Blk.run (bodyZ stp out) (v, mk (pairs B ++ false :: R) [] [] (pairs A ++ [false]) (cst c) P) =
      (accOf A.tail B.tail, mk (pairs B.tail ++ false :: R) [] [] (pairs A.tail ++ [false])
        (cst (stp c (hd0 A) (hd0 B))) ((out c (hd0 A) (hd0 B)).reverse ++ P)) := by
  -- read A
  have rA : ∀ (k : Bool → BB 6) (S : BS 6) (v : Option Bool), S 3 = pairs A ++ [false] →
      Blk.run (withTok 3 k) (v, S) = Blk.run (k (hd0 A)) (if A = [] then some false else some (hd0 A),
        if A = [] then S else Function.update S 3 (pairs A.tail ++ [false])) := by
    intro k S v hS
    rcases A with _ | ⟨x, t⟩
    · simp [withTok, TMC.B.peekA, Blk.run, hS, accSat, hd0]
    · cases x <;> simp [withTok, TMC.B.peekA, TMC.B.popA, Blk.run, hS, accSat, hd0, Function.update_apply]
  have rB : ∀ (k : Bool → BB 6) (S : BS 6) (v : Option Bool), S 0 = pairs B ++ false :: R →
      Blk.run (withTok 0 k) (v, S) = Blk.run (k (hd0 B)) (if B = [] then some false else some (hd0 B),
        if B = [] then S else Function.update S 0 (pairs B.tail ++ false :: R)) := by
    intro k S v hS
    rcases B with _ | ⟨y, u⟩
    · simp [withTok, TMC.B.peekA, Blk.run, hS, accSat, hd0]
    · cases y <;> simp [withTok, TMC.B.peekA, TMC.B.popA, Blk.run, hS, accSat, hd0, Function.update_apply]
  have rC : ∀ (k : Bool → BB 6) (S : BS 6) (v : Option Bool), S 4 = cst c →
      Blk.run (withCarry k) (v, S) = Blk.run (k c) (if c then some true else none,
        Function.update S 4 []) := by
    intro k S v hS
    cases c
    · simp [withCarry, TMC.B.peekA, Blk.run, hS, accSat, cst]
      congr 2; funext k; by_cases hk : k = 4
      · subst hk; simp [hS, cst]
      · simp [Function.update_apply, hk]
    · simp [withCarry, TMC.B.peekA, TMC.B.popA, Blk.run, hS, accSat, cst]
  simp only [bodyZ]
  rw [rA _ _ _ (by simp [mk])]
  rw [rB _ _ _ (by split_ifs <;> simp [mk, Function.update_apply])]
  rw [rC _ _ _ (by split_ifs <;> simp [mk, Function.update_apply])]
  have hstk : Function.update
      (if B = [] then
        (if A = [] then mk (pairs B ++ false :: R) [] [] (pairs A ++ [false]) (cst c) P
          else Function.update (mk (pairs B ++ false :: R) [] [] (pairs A ++ [false]) (cst c) P) 3
            (pairs A.tail ++ [false]))
        else Function.update
          (if A = [] then mk (pairs B ++ false :: R) [] [] (pairs A ++ [false]) (cst c) P
            else Function.update (mk (pairs B ++ false :: R) [] [] (pairs A ++ [false]) (cst c) P) 3
              (pairs A.tail ++ [false])) 0 (pairs B.tail ++ false :: R)) 4 [] =
      mk (pairs B.tail ++ false :: R) [] [] (pairs A.tail ++ [false]) [] P := by
    funext k
    by_cases hA : A = [] <;> by_cases hB : B = [] <;> fin_cases k <;>
      simp [mk, Function.update_apply, hA, hB]
  rw [hstk, leafZ_run stp out _ _ _ A.tail B.tail [] P _ rfl]

theorem loopZ_run (A B : List Bool) {R : List Bool} :
    Run (.whil (accSat id) (.blk (bodyZ stp out)) : BP 6)
      (accOf A B, mk (pairs B ++ false :: R) [] [] (pairs A ++ [false]) (cst false) [])
      (some false, mk (false :: R) [] [] [false] (cst (st stp A B (max A.length B.length)))
        (outZ stp out A B (max A.length B.length)))
      ((∑ i ∈ Finset.range (max A.length B.length), (1 + 1)) + 1) := by
  let N := max A.length B.length
  let F : ℕ → Option Bool × BS 6 := fun i =>
    (accOf (A.drop i) (B.drop i), mk (pairs (B.drop i) ++ false :: R) [] [] (pairs (A.drop i) ++ [false])
      (cst (st stp A B i)) (outZ stp out A B i))
  have key := Run.whil_iter (c := accSat id) (body := .blk (bodyZ stp out)) N F (fun _ => 1)
    (fun i hi => by
      have hne : A.drop i ≠ [] ∨ B.drop i ≠ [] := by
        by_cases hA : i < A.length
        · left; simp; omega
        · right; simp; omega
      have h' : i < A.length ∨ i < B.length := by simp only [N] at hi; omega
      refine ⟨by simp [F, accOf, accSat, h'], ?_⟩
      refine Run.reto (Run.blk _ (F i)) ?_
      simp only [F]
      rw [bodyZ_run _ _ _ _ _ _ hne, List.tail_drop, List.tail_drop, outZ_succ]
      rfl)
    (by simp [F, N, accOf, accSat])
  have h0 : F 0 = (accOf A B, mk (pairs B ++ false :: R) [] [] (pairs A ++ [false]) (cst false) []) := by
    simp [F, st, outZ]
  rw [← h0]
  refine Run.reto key ?_
  have hA : A.drop N = [] := List.drop_eq_nil_of_le (le_max_left _ _)
  have hB : B.drop N = [] := List.drop_eq_nil_of_le (le_max_right _ _)
  simp only [F, hA, hB]
  exact Prod.ext (by simp [accOf]) (by simp [N])

def finZ : BB 6 :=
  withCarry fun c => pushL 5 (fin c) (TMC.B.popA 3 (TMC.B.popA 0 .done))

theorem finZ_run (c : Bool) (R : List Bool) :
    Blk.run (finZ fin) (some false, mk [false] [] [] [false] (cst c) R) =
      (some false, mk [] [] [] [] [] ((fin c).reverse ++ R)) := by
  cases c <;>
  · simp only [finZ, withCarry, TMC.B.peekA, TMC.B.popA, Blk.run, run_pushL, cst, mk, accSat]
    simp
    funext k; fin_cases k <;> simp [Function.update_apply]

def progZ : BP 6 :=
  .seq (.blk (TMC.B.pushC 2 false .done)) (.seq (movePairs 0 [2]) (.seq (.blk (TMC.B.pushC 3 false .done))
    (.seq (movePairs 2 [3]) (.seq (.blk cont) (.seq (.whil (accSat id) (.blk (bodyZ stp out)))
      (.seq (.blk (finZ fin)) (moveTo 5 [1])))))))

/-- The transducer's output on bit lists `A`, `B`. -/
def zipOut (A B : List Bool) : List Bool :=
  (List.range (max A.length B.length)).flatMap (oz stp out A B) ++ fin (st stp A B (max A.length B.length))

theorem outZ_length (A B : List Bool) (hout : ∀ c x y, (out c x y).length ≤ 2) :
    ∀ i, (outZ stp out A B i).length ≤ 2 * i := by
  intro i
  induction i with
  | zero => simp [outZ]
  | succ i ih =>
    rw [outZ_succ, List.length_append, List.length_reverse]
    have := hout (st stp A B i) (hd0 (A.drop i)) (hd0 (B.drop i))
    simp only [oz]; omega

theorem progZ_run (A B : List Bool) (hout : ∀ c x y, (out c x y).length ≤ 2)
    (hfin : ∀ c, (fin c).length ≤ 3) :
    ∃ t, t ≤ 4 * A.length + 6 * max A.length B.length + 20 ∧
    Run (progZ stp out fin) (none, mk (pairs A ++ false :: (pairs B ++ [false])) [] [] [] [] [])
      (none, mk [] (zipOut stp out fin A B) [] [] [] []) t := by
  have h1 := Run.blk (TMC.B.pushC 2 false .done : BB 6) (none, mk (pairs A ++ false :: (pairs B ++ [false])) [] [] [] [] [])
  have e1 : Blk.run (TMC.B.pushC 2 false .done : BB 6) (none, mk (pairs A ++ false :: (pairs B ++ [false])) [] [] [] [] []) =
      (none, mk (pairs A ++ false :: (pairs B ++ [false])) [] [false] [] [] []) := by
    simp only [TMC.B.pushC, Blk.run]; congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e1] at h1
  have h2 := movePairs_run (0 : Fin 6) [2] (by simp) (by simp) A (pairs B ++ [false]) none
    (mk (pairs A ++ false :: (pairs B ++ [false])) [] [false] [] [] []) (by simp [mk])
  have e2 : (fun k => if k = (0 : Fin 6) then pairs B ++ [false] else if k ∈ [(2 : Fin 6)] then
      pairs A.reverse ++ mk (pairs A ++ false :: (pairs B ++ [false])) [] [false] [] [] [] k
      else mk (pairs A ++ false :: (pairs B ++ [false])) [] [false] [] [] [] k) =
      mk (pairs B ++ [false]) [] (pairs A.reverse ++ [false]) [] [] [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e2] at h2
  have h3 := Run.blk (TMC.B.pushC 3 false .done : BB 6) (none, mk (pairs B ++ [false]) [] (pairs A.reverse ++ [false]) [] [] [])
  have e3 : Blk.run (TMC.B.pushC 3 false .done : BB 6) (none, mk (pairs B ++ [false]) [] (pairs A.reverse ++ [false]) [] [] []) =
      (none, mk (pairs B ++ [false]) [] (pairs A.reverse ++ [false]) [false] [] []) := by
    simp only [TMC.B.pushC, Blk.run]; congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e3] at h3
  have h4 := movePairs_run (2 : Fin 6) [3] (by simp) (by simp) A.reverse [] none
    (mk (pairs B ++ [false]) [] (pairs A.reverse ++ [false]) [false] [] []) (by simp [mk])
  have e4 : (fun k => if k = (2 : Fin 6) then ([] : List Bool) else if k ∈ [(3 : Fin 6)] then
      pairs A.reverse.reverse ++ mk (pairs B ++ [false]) [] (pairs A.reverse ++ [false]) [false] [] [] k
      else mk (pairs B ++ [false]) [] (pairs A.reverse ++ [false]) [false] [] [] k) =
      mk (pairs B ++ [false]) [] [] (pairs A ++ [false]) [] [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e4] at h4
  have h5 := Run.blk cont (none, mk (pairs B ++ [false]) [] [] (pairs A ++ [false]) [] [])
  rw [cont_run A B none [] [] [] []] at h5
  have h6 := loopZ_run stp out A B (R := [])
  rw [show cst false = [] from rfl] at h6
  have h7 := Run.blk (finZ fin) (some false, mk [false] [] [] [false] (cst (st stp A B (max A.length B.length)))
    (outZ stp out A B (max A.length B.length)))
  rw [finZ_run] at h7
  have h8 := moveTo_run (5 : Fin 6) [1] (by simp) (by simp) (some false)
    (mk [] [] [] [] [] ((fin (st stp A B (max A.length B.length))).reverse ++
      outZ stp out A B (max A.length B.length)))
  refine ⟨_, ?_, Run.seq h1 (Run.seq h2 (Run.seq h3 (Run.seq h4 (Run.seq h5 (Run.seq h6
    (Run.seq h7 (Run.reto h8 ?_)))))))⟩
  · have hl := outZ_length stp out A B hout (max A.length B.length)
    have hf := hfin (st stp A B (max A.length B.length))
    simp only [mk, List.length_reverse, List.length_append, Finset.sum_const, Finset.card_range,
      smul_eq_mul] at *
    simp at hl hf ⊢
    omega
  · refine Prod.ext rfl ?_
    funext k
    fin_cases k <;> simp [moveToS, mk, zipOut, outZ]

/-- **Lockstep transducers over two `encodeNat` codes run in polynomial time.** -/
theorem zip_polyTime {β : Type} (eb : β → List Bool) (f : ℕ × ℕ → β)
    (hout : ∀ c x y, (out c x y).length ≤ 2) (hfin : ∀ c, (fin c).length ≤ 3)
    (hf : ∀ p : ℕ × ℕ, eb (f p) = zipOut stp out fin (Nat.bits p.1) (Nat.bits p.2)) :
    PEqualNP.Library.ComputableInPolyTime
      (fun p : ℕ × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.1 ++ PEqualNP.CircuitLowerBounds.encodeNat p.2)
      eb f := by
  refine computableInPolyTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ (progZ stp out fin) 0 1 none
    (Equiv.refl _) (Equiv.refl _) (Polynomial.C 10 * Polynomial.X + Polynomial.C 30) (fun p => ?_)
  obtain ⟨t, ht, hr⟩ := progZ_run stp out fin (Nat.bits p.1) (Nat.bits p.2) hout hfin
  refine ⟨t, ?_, ?_⟩
  · simp [PEqualNP.CircuitLowerBounds.encodeNat] at ht ⊢
    have h1 : (pairs (Nat.bits p.1)).length = 2 * (Nat.bits p.1).length := length_pairs _
    have h2 : (pairs (Nat.bits p.2)).length = 2 * (Nat.bits p.2).length := length_pairs _
    simp [pairs] at h1 h2
    omega
  · simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1, hf]
    convert hr using 3
    simp [PEqualNP.CircuitLowerBounds.encodeNat, pairs]

/-- `zip_polyTime` with its step bound kept explicit. -/
theorem zip_time {β : Type} (eb : β → List Bool) (f : ℕ × ℕ → β)
    (hout : ∀ c x y, (out c x y).length ≤ 2) (hfin : ∀ c, (fin c).length ≤ 3)
    (hf : ∀ p : ℕ × ℕ, eb (f p) = zipOut stp out fin (Nat.bits p.1) (Nat.bits p.2)) :
    PEqualNP.Library.ComputableInTime
      (fun p : ℕ × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.1 ++ PEqualNP.CircuitLowerBounds.encodeNat p.2)
      eb f (fun n => 10 * n + 30) := by
  refine computableInTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ (progZ stp out fin) 0 1 none
    (Equiv.refl _) (Equiv.refl _) (fun n => 10 * n + 30) (fun p => ?_)
  obtain ⟨t, ht, hr⟩ := progZ_run stp out fin (Nat.bits p.1) (Nat.bits p.2) hout hfin
  refine ⟨t, ?_, ?_⟩
  · simp [PEqualNP.CircuitLowerBounds.encodeNat] at ht ⊢
    have h1 : (pairs (Nat.bits p.1)).length = 2 * (Nat.bits p.1).length := length_pairs _
    have h2 : (pairs (Nat.bits p.2)).length = 2 * (Nat.bits p.2).length := length_pairs _
    simp [pairs] at h1 h2
    omega
  · simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1, hf]
    convert hr using 3
    simp [PEqualNP.CircuitLowerBounds.encodeNat, pairs]

end TMC.ZipNat
end


-- ==== PEqualNP.TMC.Cmp
section

/-! Comparison of `encodeNat` numbers via the lockstep transducer. -/

namespace TMC.Cmp
open TMC TMC.Add TMC.ZipNat

/-- Little-endian value of a bit list. -/
def val : List Bool → ℕ
  | [] => 0
  | x :: t => x.toNat + 2 * val t

theorem val_bits (a : ℕ) : val (Nat.bits a) = a := by
  induction a using Nat.binaryRec with
  | zero => rfl
  | bit b k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · cases b <;> simp [Nat.bit, val]
    · rw [Nat.bits_append_bit _ _ (by omega)]
      cases b <;> simp [Nat.bit, val, ih] <;> (try omega)

theorem val_take_lt (A : List Bool) : ∀ i, val (A.take i) < 2 ^ i := by
  induction A with
  | nil => intro i; simp [val]
  | cons x t ih =>
    intro i
    rcases i with _ | i
    · simp [val]
    · simp only [List.take_succ_cons, val, pow_succ]
      have := ih i
      cases x <;> simp <;> omega

theorem val_take_succ (A : List Bool) : ∀ i,
    val (A.take (i + 1)) = val (A.take i) + 2 ^ i * (hd0 (A.drop i)).toNat := by
  induction A with
  | nil => intro i; simp [val, hd0]
  | cons x t ih =>
    intro i
    rcases i with _ | i
    · simp [val, hd0]
    · simp only [List.take_succ_cons, List.drop_succ_cons, val, ih i, pow_succ]
      ring

theorem val_take_len (A : List Bool) (i : ℕ) (h : A.length ≤ i) : val (A.take i) = val A := by
  rw [List.take_of_length_le h]

theorem flatMap_nil' (l : List ℕ) : l.flatMap (fun _ => ([] : List Bool)) = [] := by
  induction l <;> simp_all

/-! ### `a ≤ b` -/

def gtStp (c x y : Bool) : Bool := (x && !y) || (c && (x == y))

theorem st_gt (A B : List Bool) : ∀ i,
    st gtStp A B i = decide (val (B.take i) < val (A.take i)) := by
  intro i
  induction i with
  | zero => simp [st]
  | succ i ih =>
    simp only [st, ih, val_take_succ]
    have ha := val_take_lt A i
    have hb := val_take_lt B i
    generalize val (A.take i) = va at *
    generalize val (B.take i) = vb at *
    generalize hP : 2 ^ i = P at *
    cases hd0 (A.drop i) <;> cases hd0 (B.drop i) <;> simp [gtStp] <;> omega

theorem le_polyTime : PEqualNP.Library.ComputableInPolyTime
    (fun p : ℕ × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.1 ++ PEqualNP.CircuitLowerBounds.encodeNat p.2)
    Computability.encodeBool (fun p => decide (p.1 ≤ p.2)) := by
  refine zip_polyTime gtStp (fun _ _ _ => []) (fun c => [!c]) Computability.encodeBool _
    (by simp) (by simp) (fun p => ?_)
  simp only [zipOut, show oz gtStp (fun _ _ _ => []) (Nat.bits p.1) (Nat.bits p.2) = fun _ => [] from rfl,
    flatMap_nil', List.nil_append, st_gt]
  rw [val_take_len _ _ (le_max_left _ _), val_take_len _ _ (le_max_right _ _), val_bits, val_bits]
  simp only [Computability.encodeBool, List.cons.injEq, and_true]
  by_cases h : p.1 ≤ p.2 <;> simp [h] <;> omega

/-- `le_polyTime` with its step bound kept explicit. -/
theorem le_time : PEqualNP.Library.ComputableInTime
    (fun p : ℕ × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.1 ++ PEqualNP.CircuitLowerBounds.encodeNat p.2)
    Computability.encodeBool (fun p => decide (p.1 ≤ p.2)) (fun n => 10 * n + 30) := by
  refine zip_time gtStp (fun _ _ _ => []) (fun c => [!c]) Computability.encodeBool _
    (by simp) (by simp) (fun p => ?_)
  simp only [zipOut, show oz gtStp (fun _ _ _ => []) (Nat.bits p.1) (Nat.bits p.2) = fun _ => [] from rfl,
    flatMap_nil', List.nil_append, st_gt]
  rw [val_take_len _ _ (le_max_left _ _), val_take_len _ _ (le_max_right _ _), val_bits, val_bits]
  simp only [Computability.encodeBool, List.cons.injEq, and_true]
  by_cases h : p.1 ≤ p.2 <;> simp [h] <;> omega

/-! ### `a < b` -/

def geStp (c x y : Bool) : Bool := (x && !y) || (!x && !y && c) || (x && y && c)

theorem lt_polyTime : PEqualNP.Library.ComputableInPolyTime
    (fun p : ℕ × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.1 ++ PEqualNP.CircuitLowerBounds.encodeNat p.2)
    Computability.encodeBool (fun p => decide (p.1 < p.2)) := by
  -- a < b ↔ ¬ (b ≤ a): run `gtStp` with the roles swapped
  refine zip_polyTime (fun c x y => gtStp c y x) (fun _ _ _ => []) (fun c => [c]) Computability.encodeBool _
    (by simp) (by simp) (fun p => ?_)
  have hsw : ∀ i, st (fun c x y => gtStp c y x) (Nat.bits p.1) (Nat.bits p.2) i =
      st gtStp (Nat.bits p.2) (Nat.bits p.1) i := by
    intro i; induction i with
    | zero => rfl
    | succ i ih => simp only [st, ih]
  simp only [zipOut, show oz (fun c x y => gtStp c y x) (fun _ _ _ => []) (Nat.bits p.1) (Nat.bits p.2) =
    fun _ => [] from rfl, flatMap_nil', List.nil_append, hsw, st_gt]
  rw [val_take_len _ _ (le_max_right _ _), val_take_len _ _ (le_max_left _ _), val_bits, val_bits]
  simp [Computability.encodeBool]

/-- `lt_polyTime` with its step bound kept explicit. -/
theorem lt_time : PEqualNP.Library.ComputableInTime
    (fun p : ℕ × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.1 ++ PEqualNP.CircuitLowerBounds.encodeNat p.2)
    Computability.encodeBool (fun p => decide (p.1 < p.2)) (fun n => 10 * n + 30) := by
  -- a < b ↔ ¬ (b ≤ a): run `gtStp` with the roles swapped
  refine zip_time (fun c x y => gtStp c y x) (fun _ _ _ => []) (fun c => [c]) Computability.encodeBool _
    (by simp) (by simp) (fun p => ?_)
  have hsw : ∀ i, st (fun c x y => gtStp c y x) (Nat.bits p.1) (Nat.bits p.2) i =
      st gtStp (Nat.bits p.2) (Nat.bits p.1) i := by
    intro i; induction i with
    | zero => rfl
    | succ i ih => simp only [st, ih]
  simp only [zipOut, show oz (fun c x y => gtStp c y x) (fun _ _ _ => []) (Nat.bits p.1) (Nat.bits p.2) =
    fun _ => [] from rfl, flatMap_nil', List.nil_append, hsw, st_gt]
  rw [val_take_len _ _ (le_max_right _ _), val_take_len _ _ (le_max_left _ _), val_bits, val_bits]
  simp [Computability.encodeBool]

/-! ### `a = b` -/

def neStp (c x y : Bool) : Bool := c || (x != y)

theorem st_ne (A B : List Bool) : ∀ i,
    st neStp A B i = decide (val (A.take i) ≠ val (B.take i)) := by
  intro i
  induction i with
  | zero => simp [st]
  | succ i ih =>
    simp only [st, ih, val_take_succ]
    have ha := val_take_lt A i
    have hb := val_take_lt B i
    generalize val (A.take i) = va at *
    generalize val (B.take i) = vb at *
    generalize hP : 2 ^ i = P at *
    cases hd0 (A.drop i) <;> cases hd0 (B.drop i) <;> simp [neStp] <;> omega

theorem eq_polyTime : PEqualNP.Library.ComputableInPolyTime
    (fun p : ℕ × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.1 ++ PEqualNP.CircuitLowerBounds.encodeNat p.2)
    Computability.encodeBool (fun p => decide (p.1 = p.2)) := by
  refine zip_polyTime neStp (fun _ _ _ => []) (fun c => [!c]) Computability.encodeBool _
    (by simp) (by simp) (fun p => ?_)
  simp only [zipOut, show oz neStp (fun _ _ _ => []) (Nat.bits p.1) (Nat.bits p.2) = fun _ => [] from rfl,
    flatMap_nil', List.nil_append, st_ne]
  rw [val_take_len _ _ (le_max_left _ _), val_take_len _ _ (le_max_right _ _), val_bits, val_bits]
  simp [Computability.encodeBool]

/-- `eq_polyTime` with its step bound kept explicit. -/
theorem eq_time : PEqualNP.Library.ComputableInTime
    (fun p : ℕ × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.1 ++ PEqualNP.CircuitLowerBounds.encodeNat p.2)
    Computability.encodeBool (fun p => decide (p.1 = p.2)) (fun n => 10 * n + 30) := by
  refine zip_time neStp (fun _ _ _ => []) (fun c => [!c]) Computability.encodeBool _
    (by simp) (by simp) (fun p => ?_)
  simp only [zipOut, show oz neStp (fun _ _ _ => []) (Nat.bits p.1) (Nat.bits p.2) = fun _ => [] from rfl,
    flatMap_nil', List.nil_append, st_ne]
  rw [val_take_len _ _ (le_max_left _ _), val_take_len _ _ (le_max_right _ _), val_bits, val_bits]
  simp [Computability.encodeBool]

end TMC.Cmp

#print axioms TMC.Cmp.le_polyTime
#print axioms TMC.Cmp.lt_polyTime
#print axioms TMC.Cmp.eq_polyTime
end


-- ==== PEqualNP.TMC.ZipN
section

/-! Normalized lockstep transducers: one result bit per position, then strip high zeros
(or clear the result).  Output is a canonical `encodeNat`. -/

namespace TMC.ZipN
open TMC Prog TMC.Add TMC.ZipNat TMC.Cmp

/-! ### canonical bit lists -/

def norm (R : List Bool) : List Bool := (R.reverse.dropWhile (fun b => !b)).reverse

theorem val_append (L M : List Bool) : val (L ++ M) = val L + 2 ^ L.length * val M := by
  induction L with
  | nil => simp [val]
  | cons x t ih => simp only [List.cons_append, val, ih, List.length_cons, pow_succ]; ring

theorem val_allFalse : ∀ M : List Bool, (∀ x ∈ M, x = false) → val M = 0
  | [], _ => rfl
  | x :: t, h => by
    have hx := h x (by simp)
    have := val_allFalse t (fun y hy => h y (by simp [hy]))
    simp [val, hx, this]

theorem val_norm (R : List Bool) : val (norm R) = val R := by
  have hsplit : R = norm R ++ (R.reverse.takeWhile (fun b => !b)).reverse := by
    unfold norm
    rw [← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]
  conv_rhs => rw [hsplit]
  have h0 : val (R.reverse.takeWhile (fun b => !b)).reverse = 0 :=
    val_allFalse _ (fun x hx => by
      have := List.mem_takeWhile_imp (List.mem_reverse.mp hx)
      simpa using this)
  rw [val_append, h0]
  simp

theorem head_dropWhile_not : ∀ l : List Bool, (l.dropWhile (fun b => !b)).head? ≠ some false
  | [] => by simp
  | x :: t => by
    cases x
    · simpa [List.dropWhile_cons] using head_dropWhile_not t
    · simp [List.dropWhile_cons]

theorem bits_val : ∀ L : List Bool, L.getLast? ≠ some false → Nat.bits (val L) = L
  | [], _ => rfl
  | x :: t, h => by
    rcases t with _ | ⟨y, u⟩
    · cases x
      · simp at h
      · rfl
    · have ht : (y :: u).getLast? ≠ some false := by
        rw [List.getLast?_cons_cons] at h; exact h
      have ih := bits_val (y :: u) ht
      have hne : val (y :: u) ≠ 0 := by
        intro h0; rw [h0] at ih; simp at ih
      have : val (x :: y :: u) = Nat.bit x (val (y :: u)) := by
        cases x <;> simp [val, Nat.bit] <;> omega
      rw [this, Nat.bits_append_bit _ _ (fun h0 => absurd h0 hne), ih]

theorem bits_val_norm (R : List Bool) : Nat.bits (val R) = norm R := by
  rw [← val_norm, bits_val]
  unfold norm
  rw [List.getLast?_reverse]
  exact head_dropWhile_not _

theorem pairs_reverse (L : List Bool) : (pairs L).reverse = L.reverse.flatMap (fun x => [x, true]) := by
  induction L with
  | nil => rfl
  | cons b xs ih => simp [ih, List.flatMap_append]

/-! ### the strip loop -/

def stripB {n : ℕ} (a : Fin n) : BB n := TMC.B.popA a (TMC.B.popA a (TMC.B.peekA a .done))

theorem strip_run {n : ℕ} (a : Fin n) : ∀ (D : List Bool) (S : BS n), S a = D.flatMap (fun x => [x, true]) →
    ∃ v' t, t ≤ 2 * D.length + 1 ∧
      Run (.whil (accSat (fun b => !b)) (.blk (stripB a)) : BP n) ((S a).head?, S)
        (v', Function.update S a ((D.dropWhile (fun b => !b)).flatMap (fun x => [x, true]))) t
  | [], S, h => ⟨_, 1, by simp, by
      refine Run.reto (Run.whil_f (by simp [h, accSat])) ?_
      simp only [List.flatMap_nil] at h
      simp only [List.dropWhile_nil, List.flatMap_nil]
      rw [← h, Function.update_eq_self]⟩
  | true :: t, S, h => ⟨_, 1, by simp, by
      refine Run.reto (Run.whil_f (by simp [h, accSat])) ?_
      simp only [List.dropWhile_cons, Bool.not_true, Bool.false_eq_true, ite_false]
      rw [← h, Function.update_eq_self]⟩
  | false :: t, S, h => by
      let S' := Function.update S a (t.flatMap (fun x => [x, true]))
      obtain ⟨v', t', ht', hr⟩ := strip_run a t S' (by simp [S'])
      refine ⟨v', 1 + t' + 1, by simp; omega, ?_⟩
      have hb : Blk.run (stripB a) ((S a).head?, S) = ((S' a).head?, S') := by
        simp only [stripB, TMC.B.popA, TMC.B.peekA, Blk.run, h]
        simp [S', Function.update_idem]
      have e : Function.update S' a ((t.dropWhile (fun b => !b)).flatMap (fun x => [x, true])) =
          Function.update S a (((false :: t).dropWhile (fun b => !b)).flatMap (fun x => [x, true])) := by
        simp [S', Function.update_idem, List.dropWhile_cons]
      rw [← e]
      exact Run.whil_t (by simp [h, accSat]) (hb ▸ Run.blk _ _) hr

/-! ### the machine -/

variable (stp o : Bool → Bool → Bool → Bool) (fe : Bool → List Bool) (clr : Bool → Bool)

/-- per-position output: one bit, as a token. -/
def outT : Bool → Bool → Bool → List Bool := fun c x y => [true, o c x y]

/-- result bits per position. -/
def obits (A B : List Bool) (i : ℕ) : List Bool :=
  (List.range i).map (fun j => o (st stp A B j) (hd0 (A.drop j)) (hd0 (B.drop j)))

theorem outZ_T (A B : List Bool) : ∀ i, outZ stp (outT o) A B i = (pairs (obits stp o A B i)).reverse := by
  intro i
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [outZ_succ, ih]
    simp only [obits, List.range_succ, List.map_append, pairs_append, List.reverse_append]
    rfl

/-- the full result list before normalization. -/
def resN (A B : List Bool) : List Bool :=
  obits stp o A B (max A.length B.length) ++ fe (st stp A B (max A.length B.length))

def preN : BP 6 :=
  .seq (.blk (TMC.B.pushC 2 false .done)) (.seq (movePairs 0 [2]) (.seq (.blk (TMC.B.pushC 3 false .done))
    (.seq (movePairs 2 [3]) (.seq (.blk cont) (.whil (accSat id) (.blk (bodyZ stp (outT o))))))))

theorem preN_run (A B : List Bool) :
    ∃ t, t ≤ 4 * A.length + 2 * max A.length B.length + 10 ∧
    Run (preN stp o) (none, mk (pairs A ++ false :: (pairs B ++ [false])) [] [] [] [] [])
      (some false, mk [false] [] [] [false] (cst (st stp A B (max A.length B.length)))
        (pairs (obits stp o A B (max A.length B.length))).reverse) t := by
  have h1 := Run.blk (TMC.B.pushC 2 false .done : BB 6) (none, mk (pairs A ++ false :: (pairs B ++ [false])) [] [] [] [] [])
  have e1 : Blk.run (TMC.B.pushC 2 false .done : BB 6) (none, mk (pairs A ++ false :: (pairs B ++ [false])) [] [] [] [] []) =
      (none, mk (pairs A ++ false :: (pairs B ++ [false])) [] [false] [] [] []) := by
    simp only [TMC.B.pushC, Blk.run]; congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e1] at h1
  have h2 := movePairs_run (0 : Fin 6) [2] (by simp) (by simp) A (pairs B ++ [false]) none
    (mk (pairs A ++ false :: (pairs B ++ [false])) [] [false] [] [] []) (by simp [mk])
  have e2 : (fun k => if k = (0 : Fin 6) then pairs B ++ [false] else if k ∈ [(2 : Fin 6)] then
      pairs A.reverse ++ mk (pairs A ++ false :: (pairs B ++ [false])) [] [false] [] [] [] k
      else mk (pairs A ++ false :: (pairs B ++ [false])) [] [false] [] [] [] k) =
      mk (pairs B ++ [false]) [] (pairs A.reverse ++ [false]) [] [] [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e2] at h2
  have h3 := Run.blk (TMC.B.pushC 3 false .done : BB 6) (none, mk (pairs B ++ [false]) [] (pairs A.reverse ++ [false]) [] [] [])
  have e3 : Blk.run (TMC.B.pushC 3 false .done : BB 6) (none, mk (pairs B ++ [false]) [] (pairs A.reverse ++ [false]) [] [] []) =
      (none, mk (pairs B ++ [false]) [] (pairs A.reverse ++ [false]) [false] [] []) := by
    simp only [TMC.B.pushC, Blk.run]; congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e3] at h3
  have h4 := movePairs_run (2 : Fin 6) [3] (by simp) (by simp) A.reverse [] none
    (mk (pairs B ++ [false]) [] (pairs A.reverse ++ [false]) [false] [] []) (by simp [mk])
  have e4 : (fun k => if k = (2 : Fin 6) then ([] : List Bool) else if k ∈ [(3 : Fin 6)] then
      pairs A.reverse.reverse ++ mk (pairs B ++ [false]) [] (pairs A.reverse ++ [false]) [false] [] [] k
      else mk (pairs B ++ [false]) [] (pairs A.reverse ++ [false]) [false] [] [] k) =
      mk (pairs B ++ [false]) [] [] (pairs A ++ [false]) [] [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e4] at h4
  have h5 := Run.blk cont (none, mk (pairs B ++ [false]) [] [] (pairs A ++ [false]) [] [])
  rw [cont_run A B none [] [] [] []] at h5
  have h6 := loopZ_run stp (outT o) A B (R := [])
  rw [show cst false = [] from rfl, outZ_T] at h6
  refine ⟨_, ?_, Run.seq h1 (Run.seq h2 (Run.seq h3 (Run.seq h4 (Run.seq h5 h6))))⟩
  simp only [mk, Finset.sum_const, Finset.card_range, smul_eq_mul] at *
  simp
  omega

def finN : BB 6 :=
  withCarry fun c => pushL 5 (pairs (fe c)) (TMC.B.popA 3 (TMC.B.popA 0
    (TMC.B.pushC 1 false (.load (fun _ => some (clr c)) .done))))

theorem finN_run (c : Bool) (R : List Bool) :
    Blk.run (finN fe clr) (some false, mk [false] [] [] [false] (cst c) R) =
      (some (clr c), mk [] [false] [] [] [] ((pairs (fe c)).reverse ++ R)) := by
  cases c <;>
  · simp only [finN, withCarry, TMC.B.peekA, TMC.B.popA, TMC.B.pushC, Blk.run, run_pushL, cst, mk, accSat]
    simp
    funext k; fin_cases k <;> simp [Function.update_apply]

def cleanN : BP 6 :=
  .ite (accSat id) (moveTo 5 [])
    (.seq (.blk (TMC.B.peekA 5 .done)) (.whil (accSat (fun b => !b)) (.blk (stripB 5))))

theorem cleanN_run (c : Bool) (R : List Bool) :
    ∃ t v, t ≤ 4 * R.length + 4 ∧
    Run cleanN (some c, mk [] [false] [] [] [] (pairs R).reverse)
      (v, mk [] [false] [] [] [] (pairs (if c then [] else norm R)).reverse) t := by
  cases c
  · obtain ⟨v, t, ht, hr⟩ := strip_run 5 R.reverse (mk [] [false] [] [] [] (pairs R).reverse)
      (by simp [mk, pairs_reverse])
    have hb := Run.blk (TMC.B.peekA 5 .done : BB 6) (some false, mk [] [false] [] [] [] (pairs R).reverse)
    have eb : Blk.run (TMC.B.peekA 5 .done : BB 6) (some false, mk [] [false] [] [] [] (pairs R).reverse) =
        ((mk [] [false] [] [] [] (pairs R).reverse 5).head?, mk [] [false] [] [] [] (pairs R).reverse) := rfl
    rw [eb] at hb
    refine ⟨_, v, ?_, Run.ite_f (by simp [accSat]) (Run.seq hb (Run.reto hr ?_))⟩
    · simp at ht ⊢; omega
    · simp only [Bool.false_eq_true, ite_false]
      congr 1
      funext k; fin_cases k <;> simp [mk, norm, pairs_reverse]
  · have h := moveTo_run (5 : Fin 6) [] (by simp) (by simp) (some true) (mk [] [false] [] [] [] (pairs R).reverse)
    refine ⟨_, none, ?_, Run.ite_t (by simp [accSat]) (Run.reto h ?_)⟩
    · simp [mk]; omega
    · simp only [ite_true]
      congr 1
      funext k; fin_cases k <;> simp [moveToS, mk]

def progN : BP 6 :=
  .seq (preN stp o) (.seq (.blk (finN fe clr)) (.seq cleanN (moveTo 5 [1])))

theorem progN_run (A B : List Bool) (hfe : ∀ c, (fe c).length ≤ 1) :
    ∃ t, t ≤ 4 * A.length + 10 * max A.length B.length + 26 ∧
    Run (progN stp o fe clr) (none, mk (pairs A ++ false :: (pairs B ++ [false])) [] [] [] [] [])
      (none, mk [] (pairs (if clr (st stp A B (max A.length B.length)) then [] else norm (resN stp o fe A B)) ++ [false])
        [] [] [] []) t := by
  obtain ⟨t1, ht1, h1⟩ := preN_run stp o A B
  have h2 := Run.blk (finN fe clr) (some false, mk [false] [] [] [false] (cst (st stp A B (max A.length B.length)))
    (pairs (obits stp o A B (max A.length B.length))).reverse)
  rw [finN_run, ← List.reverse_append, ← pairs_append] at h2
  rw [show obits stp o A B (max A.length B.length) ++ fe (st stp A B (max A.length B.length)) =
      resN stp o fe A B from rfl] at h2
  obtain ⟨t3, v3, ht3, h3⟩ := cleanN_run (clr (st stp A B (max A.length B.length))) (resN stp o fe A B)
  have hlen : (resN stp o fe A B).length ≤ max A.length B.length + 1 := by
    have := hfe (st stp A B (max A.length B.length)); simp [resN, obits]; omega
  have hnl : (norm (resN stp o fe A B)).length ≤ (resN stp o fe A B).length := by
    simp only [norm, List.length_reverse]
    exact (List.length_dropWhile_le _ _).trans (by simp)
  set Q := (if clr (st stp A B (max A.length B.length)) = true then [] else norm (resN stp o fe A B)) with hQ
  have hQl : Q.length ≤ max A.length B.length + 1 := by
    rw [hQ]; split_ifs
    · simp
    · omega
  have h4 := moveTo_run (5 : Fin 6) [1] (by simp) (by simp) v3 (mk [] [false] [] [] [] (pairs Q).reverse)
  refine ⟨_, ?_, Run.seq h1 (Run.seq h2 (Run.seq h3 (Run.reto h4 ?_)))⟩
  · simp [mk] at ht3 ⊢
    omega
  · congr 1
    funext k; fin_cases k <;> simp [moveToS, mk]

/-- **Normalized lockstep transducers are polynomial-time `encodeNat` maps.** -/
theorem zipN_polyTime (f : ℕ × ℕ → ℕ) (hfe : ∀ c, (fe c).length ≤ 1)
    (hf : ∀ p : ℕ × ℕ, f p = if clr (st stp (Nat.bits p.1) (Nat.bits p.2)
      (max (Nat.bits p.1).length (Nat.bits p.2).length)) then 0
      else val (resN stp o fe (Nat.bits p.1) (Nat.bits p.2))) :
    PEqualNP.Library.ComputableInPolyTime
      (fun p : ℕ × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.1 ++ PEqualNP.CircuitLowerBounds.encodeNat p.2)
      PEqualNP.CircuitLowerBounds.encodeNat f := by
  refine computableInPolyTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ (progN stp o fe clr) 0 1 none
    (Equiv.refl _) (Equiv.refl _) (Polynomial.C 10 * Polynomial.X + Polynomial.C 40) (fun p => ?_)
  obtain ⟨t, ht, hr⟩ := progN_run stp o fe clr (Nat.bits p.1) (Nat.bits p.2) hfe
  refine ⟨t, ?_, ?_⟩
  · simp [PEqualNP.CircuitLowerBounds.encodeNat] at ht ⊢
    have h1 : (pairs (Nat.bits p.1)).length = 2 * (Nat.bits p.1).length := length_pairs _
    have h2 : (pairs (Nat.bits p.2)).length = 2 * (Nat.bits p.2).length := length_pairs _
    simp [pairs] at h1 h2
    omega
  · simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1]
    have hout : PEqualNP.CircuitLowerBounds.encodeNat (f p) =
        pairs (if clr (st stp (Nat.bits p.1) (Nat.bits p.2)
          (max (Nat.bits p.1).length (Nat.bits p.2).length)) then [] else
          norm (resN stp o fe (Nat.bits p.1) (Nat.bits p.2))) ++ [false] := by
      rw [hf]
      split_ifs
      · rfl
      · show pairs (Nat.bits _) ++ [false] = _
        rw [bits_val_norm]
    rw [hout]
    convert hr using 3
    simp [PEqualNP.CircuitLowerBounds.encodeNat, pairs]

/-- `zipN_polyTime` with its step bound kept explicit. -/
theorem zipN_time (f : ℕ × ℕ → ℕ) (hfe : ∀ c, (fe c).length ≤ 1)
    (hf : ∀ p : ℕ × ℕ, f p = if clr (st stp (Nat.bits p.1) (Nat.bits p.2)
      (max (Nat.bits p.1).length (Nat.bits p.2).length)) then 0
      else val (resN stp o fe (Nat.bits p.1) (Nat.bits p.2))) :
    PEqualNP.Library.ComputableInTime
      (fun p : ℕ × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.1 ++ PEqualNP.CircuitLowerBounds.encodeNat p.2)
      PEqualNP.CircuitLowerBounds.encodeNat f (fun n => 10 * n + 40) := by
  refine computableInTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ (progN stp o fe clr) 0 1 none
    (Equiv.refl _) (Equiv.refl _) (fun n => 10 * n + 40) (fun p => ?_)
  obtain ⟨t, ht, hr⟩ := progN_run stp o fe clr (Nat.bits p.1) (Nat.bits p.2) hfe
  refine ⟨t, ?_, ?_⟩
  · simp [PEqualNP.CircuitLowerBounds.encodeNat] at ht ⊢
    have h1 : (pairs (Nat.bits p.1)).length = 2 * (Nat.bits p.1).length := length_pairs _
    have h2 : (pairs (Nat.bits p.2)).length = 2 * (Nat.bits p.2).length := length_pairs _
    simp [pairs] at h1 h2
    omega
  · simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1]
    have hout : PEqualNP.CircuitLowerBounds.encodeNat (f p) =
        pairs (if clr (st stp (Nat.bits p.1) (Nat.bits p.2)
          (max (Nat.bits p.1).length (Nat.bits p.2).length)) then [] else
          norm (resN stp o fe (Nat.bits p.1) (Nat.bits p.2))) ++ [false] := by
      rw [hf]
      split_ifs
      · rfl
      · show pairs (Nat.bits _) ++ [false] = _
        rw [bits_val_norm]
    rw [hout]
    convert hr using 3
    simp [PEqualNP.CircuitLowerBounds.encodeNat, pairs]

end TMC.ZipN
end


-- ==== PEqualNP.TMC.ZipSel
section

/-! Two-stream lockstep transducers with a final selection: emit one bit stream onto stack 5
and another onto stack 2, then keep one of them (by the final state), normalize it, output it. -/

namespace TMC.ZipSel
open TMC Prog TMC.Add TMC.ZipNat TMC.Cmp TMC.ZipN

variable (stp o1 o2 : Bool → Bool → Bool → Bool) (sel : Bool → Bool)

def leafS (x y c : Bool) : BB 6 :=
  pushL 5 [true, o1 c x y] (pushL 2 [true, o2 c x y]
    (if stp c x y then TMC.B.pushC 4 true cont else cont))

def bodyS : BB 6 := withTok 3 fun x => withTok 0 fun y => withCarry fun c => leafS stp o1 o2 x y c

theorem leafS_run (x y c : Bool) (A B : List Bool) (s4 Q P : List Bool) (v : Option Bool)
    (h4 : s4 = []) :
    Blk.run (leafS stp o1 o2 x y c) (v, mk (pairs B ++ [false]) [] Q (pairs A ++ [false]) s4 P) =
      (accOf A B, mk (pairs B ++ [false]) [] (o2 c x y :: true :: Q) (pairs A ++ [false])
        (cst (stp c x y)) (o1 c x y :: true :: P)) := by
  subst h4
  simp only [leafS, run_pushL]
  have e : Function.update (Function.update (mk (pairs B ++ [false]) [] Q (pairs A ++ [false]) [] P) 5
      ([true, o1 c x y].reverse ++ mk (pairs B ++ [false]) [] Q (pairs A ++ [false]) [] P 5)) 2
      ([true, o2 c x y].reverse ++ Function.update (mk (pairs B ++ [false]) [] Q (pairs A ++ [false]) [] P) 5
        ([true, o1 c x y].reverse ++ mk (pairs B ++ [false]) [] Q (pairs A ++ [false]) [] P 5) 2) =
      mk (pairs B ++ [false]) [] (o2 c x y :: true :: Q) (pairs A ++ [false]) [] (o1 c x y :: true :: P) := by
    funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e]
  cases hs : stp c x y
  · simp only [ite_false, Bool.false_eq_true]
    rw [cont_run]; rfl
  · simp only [ite_true, TMC.B.pushC, Blk.run]
    have e2 : Function.update (mk (pairs B ++ [false]) [] (o2 c x y :: true :: Q) (pairs A ++ [false]) []
          (o1 c x y :: true :: P)) 4
        (true :: mk (pairs B ++ [false]) [] (o2 c x y :: true :: Q) (pairs A ++ [false]) []
          (o1 c x y :: true :: P) 4) =
        mk (pairs B ++ [false]) [] (o2 c x y :: true :: Q) (pairs A ++ [false]) [true] (o1 c x y :: true :: P) := by
      funext k; fin_cases k <;> simp [Function.update_apply, mk]
    rw [e2, cont_run]; rfl

theorem bodyS_run (A B : List Bool) (c : Bool) (Q P : List Bool) (h : A ≠ [] ∨ B ≠ [])
    (v : Option Bool) :
    Blk.run (bodyS stp o1 o2) (v, mk (pairs B ++ [false]) [] Q (pairs A ++ [false]) (cst c) P) =
      (accOf A.tail B.tail, mk (pairs B.tail ++ [false]) [] (o2 c (hd0 A) (hd0 B) :: true :: Q)
        (pairs A.tail ++ [false]) (cst (stp c (hd0 A) (hd0 B))) (o1 c (hd0 A) (hd0 B) :: true :: P)) := by
  have rA : ∀ (k : Bool → BB 6) (S : BS 6) (v : Option Bool), S 3 = pairs A ++ [false] →
      Blk.run (withTok 3 k) (v, S) = Blk.run (k (hd0 A)) (if A = [] then some false else some (hd0 A),
        if A = [] then S else Function.update S 3 (pairs A.tail ++ [false])) := by
    intro k S v hS
    rcases A with _ | ⟨x, t⟩
    · simp [withTok, TMC.B.peekA, Blk.run, hS, accSat, hd0]
    · cases x <;> simp [withTok, TMC.B.peekA, TMC.B.popA, Blk.run, hS, accSat, hd0, Function.update_apply]
  have rB : ∀ (k : Bool → BB 6) (S : BS 6) (v : Option Bool), S 0 = pairs B ++ [false] →
      Blk.run (withTok 0 k) (v, S) = Blk.run (k (hd0 B)) (if B = [] then some false else some (hd0 B),
        if B = [] then S else Function.update S 0 (pairs B.tail ++ [false])) := by
    intro k S v hS
    rcases B with _ | ⟨y, u⟩
    · simp [withTok, TMC.B.peekA, Blk.run, hS, accSat, hd0]
    · cases y <;> simp [withTok, TMC.B.peekA, TMC.B.popA, Blk.run, hS, accSat, hd0, Function.update_apply]
  have rC : ∀ (k : Bool → BB 6) (S : BS 6) (v : Option Bool), S 4 = cst c →
      Blk.run (withCarry k) (v, S) = Blk.run (k c) (if c then some true else none,
        Function.update S 4 []) := by
    intro k S v hS
    cases c
    · simp [withCarry, TMC.B.peekA, Blk.run, hS, accSat, cst]
      congr 2; funext k; by_cases hk : k = 4
      · subst hk; simp [hS, cst]
      · simp [Function.update_apply, hk]
    · simp [withCarry, TMC.B.peekA, TMC.B.popA, Blk.run, hS, accSat, cst]
  simp only [bodyS]
  rw [rA _ _ _ (by simp [mk])]
  rw [rB _ _ _ (by split_ifs <;> simp [mk, Function.update_apply])]
  rw [rC _ _ _ (by split_ifs <;> simp [mk, Function.update_apply])]
  have hstk : Function.update
      (if B = [] then
        (if A = [] then mk (pairs B ++ [false]) [] Q (pairs A ++ [false]) (cst c) P
          else Function.update (mk (pairs B ++ [false]) [] Q (pairs A ++ [false]) (cst c) P) 3
            (pairs A.tail ++ [false]))
        else Function.update
          (if A = [] then mk (pairs B ++ [false]) [] Q (pairs A ++ [false]) (cst c) P
            else Function.update (mk (pairs B ++ [false]) [] Q (pairs A ++ [false]) (cst c) P) 3
              (pairs A.tail ++ [false])) 0 (pairs B.tail ++ [false])) 4 [] =
      mk (pairs B.tail ++ [false]) [] Q (pairs A.tail ++ [false]) [] P := by
    funext k
    by_cases hA : A = [] <;> by_cases hB : B = [] <;> fin_cases k <;>
      simp [mk, Function.update_apply, hA, hB]
  rw [hstk, leafS_run stp o1 o2 _ _ _ A.tail B.tail [] Q P _ rfl]

theorem obits_succ' (o : Bool → Bool → Bool → Bool) (A B : List Bool) (i : ℕ) :
    (pairs (obits stp o A B (i + 1))).reverse =
      o (st stp A B i) (hd0 (A.drop i)) (hd0 (B.drop i)) :: true :: (pairs (obits stp o A B i)).reverse := by
  simp [obits, List.range_succ, pairs_append]

theorem loopS_run (A B : List Bool) :
    Run (.whil (accSat id) (.blk (bodyS stp o1 o2)) : BP 6)
      (accOf A B, mk (pairs B ++ [false]) [] [] (pairs A ++ [false]) (cst false) [])
      (some false, mk [false] [] (pairs (obits stp o2 A B (max A.length B.length))).reverse [false]
        (cst (st stp A B (max A.length B.length)))
        (pairs (obits stp o1 A B (max A.length B.length))).reverse)
      ((∑ i ∈ Finset.range (max A.length B.length), (1 + 1)) + 1) := by
  let N := max A.length B.length
  let F : ℕ → Option Bool × BS 6 := fun i =>
    (accOf (A.drop i) (B.drop i), mk (pairs (B.drop i) ++ [false]) [] (pairs (obits stp o2 A B i)).reverse
      (pairs (A.drop i) ++ [false]) (cst (st stp A B i)) (pairs (obits stp o1 A B i)).reverse)
  have key := Run.whil_iter (c := accSat id) (body := .blk (bodyS stp o1 o2)) N F (fun _ => 1)
    (fun i hi => by
      have hne : A.drop i ≠ [] ∨ B.drop i ≠ [] := by
        by_cases hA : i < A.length
        · left; simp; omega
        · right; simp; omega
      have h' : i < A.length ∨ i < B.length := by simp only [N] at hi; omega
      refine ⟨by simp [F, accOf, accSat, h'], ?_⟩
      refine Run.reto (Run.blk _ (F i)) ?_
      simp only [F]
      rw [bodyS_run _ _ _ _ _ _ _ _ hne, List.tail_drop, List.tail_drop, obits_succ', obits_succ']
      rfl)
    (by simp [F, N, accOf, accSat])
  have h0 : F 0 = (accOf A B, mk (pairs B ++ [false]) [] [] (pairs A ++ [false]) (cst false) []) := by
    simp [F, st, obits]
  rw [← h0]
  refine Run.reto key ?_
  have hA : A.drop N = [] := List.drop_eq_nil_of_le (le_max_left _ _)
  have hB : B.drop N = [] := List.drop_eq_nil_of_le (le_max_right _ _)
  simp only [F, hA, hB]
  exact Prod.ext (by simp [accOf]) (by simp [N])

/-- keep stream `a`, discard stream `b`, normalize `a` and move it to the output. -/
def pick (a b : Fin 6) : BP 6 :=
  .seq (moveTo b []) (.seq (.blk (TMC.B.peekA a .done))
    (.seq (.whil (accSat (fun b => !b)) (.blk (stripB a))) (moveTo a [1])))

theorem pick_run (a b : Fin 6) (hab : a ≠ b) (ha1 : a ≠ 1) (hb1 : b ≠ 1) (R : List Bool) (v : Option Bool)
    (S : BS 6) (hSa : S a = (pairs R).reverse) (hS1 : S 1 = [false])
    (hz : ∀ k, k ≠ a → k ≠ b → k ≠ 1 → S k = []) :
    ∃ t, t ≤ 2 * (S b).length + 6 * R.length + 6 ∧
      Run (pick a b) (v, S) (none, fun k => if k = 1 then pairs (norm R) ++ [false] else []) t := by
  have h1 := moveTo_run b [] (by simp) (by simp) v S
  let S1 := moveToS b [] S
  have hS1a : S1 a = (pairs R).reverse := by simp [S1, moveToS, hab, hSa]
  have h2 := Run.blk (TMC.B.peekA a .done : BB 6) (none, S1)
  have e2 : Blk.run (TMC.B.peekA a .done : BB 6) (none, S1) = ((S1 a).head?, S1) := rfl
  rw [e2] at h2
  obtain ⟨v3, t3, ht3, h3⟩ := strip_run a R.reverse S1 (by rw [hS1a, pairs_reverse])
  have hnorm : (R.reverse.dropWhile (fun b => !b)).flatMap (fun x => [x, true]) = (pairs (norm R)).reverse := by
    rw [pairs_reverse]; unfold ZipN.norm; rw [List.reverse_reverse]
  rw [hnorm] at h3
  have h4 := moveTo_run a [1] (by simp [ha1]) (by simp) v3 (Function.update S1 a (pairs (norm R)).reverse)
  refine ⟨_, ?_, Run.seq h1 (Run.seq h2 (Run.seq h3 (Run.reto h4 ?_)))⟩
  · have hnl : (norm R).length ≤ R.length := by
      simp only [ZipN.norm, List.length_reverse]
      exact (List.length_dropWhile_le _ _).trans (by simp)
    simp at ht3 ⊢
    omega
  · congr 1
    funext k
    by_cases hk1 : k = 1
    · subst hk1
      simp [moveToS, Ne.symm ha1, S1, Ne.symm hb1, hS1, Function.update_apply]
    · by_cases hka : k = a
      · subst hka; simp [moveToS, hk1]
      · by_cases hkb : k = b
        · subst hkb; simp [moveToS, hk1, hka, S1, Function.update_apply]
        · simp [moveToS, hk1, hka, hkb, S1, Function.update_apply, hz k hka hkb hk1]

def preS : BP 6 :=
  .seq (.blk (TMC.B.pushC 2 false .done)) (.seq (movePairs 0 [2]) (.seq (.blk (TMC.B.pushC 3 false .done))
    (.seq (movePairs 2 [3]) (.seq (.blk cont) (.whil (accSat id) (.blk (bodyS stp o1 o2)))))))

theorem preS_run (A B : List Bool) :
    ∃ t, t ≤ 4 * A.length + 2 * max A.length B.length + 10 ∧
    Run (preS stp o1 o2) (none, mk (pairs A ++ false :: (pairs B ++ [false])) [] [] [] [] [])
      (some false, mk [false] [] (pairs (obits stp o2 A B (max A.length B.length))).reverse [false]
        (cst (st stp A B (max A.length B.length)))
        (pairs (obits stp o1 A B (max A.length B.length))).reverse) t := by
  have h1 := Run.blk (TMC.B.pushC 2 false .done : BB 6) (none, mk (pairs A ++ false :: (pairs B ++ [false])) [] [] [] [] [])
  have e1 : Blk.run (TMC.B.pushC 2 false .done : BB 6) (none, mk (pairs A ++ false :: (pairs B ++ [false])) [] [] [] [] []) =
      (none, mk (pairs A ++ false :: (pairs B ++ [false])) [] [false] [] [] []) := by
    simp only [TMC.B.pushC, Blk.run]; congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e1] at h1
  have h2 := movePairs_run (0 : Fin 6) [2] (by simp) (by simp) A (pairs B ++ [false]) none
    (mk (pairs A ++ false :: (pairs B ++ [false])) [] [false] [] [] []) (by simp [mk])
  have e2 : (fun k => if k = (0 : Fin 6) then pairs B ++ [false] else if k ∈ [(2 : Fin 6)] then
      pairs A.reverse ++ mk (pairs A ++ false :: (pairs B ++ [false])) [] [false] [] [] [] k
      else mk (pairs A ++ false :: (pairs B ++ [false])) [] [false] [] [] [] k) =
      mk (pairs B ++ [false]) [] (pairs A.reverse ++ [false]) [] [] [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e2] at h2
  have h3 := Run.blk (TMC.B.pushC 3 false .done : BB 6) (none, mk (pairs B ++ [false]) [] (pairs A.reverse ++ [false]) [] [] [])
  have e3 : Blk.run (TMC.B.pushC 3 false .done : BB 6) (none, mk (pairs B ++ [false]) [] (pairs A.reverse ++ [false]) [] [] []) =
      (none, mk (pairs B ++ [false]) [] (pairs A.reverse ++ [false]) [false] [] []) := by
    simp only [TMC.B.pushC, Blk.run]; congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e3] at h3
  have h4 := movePairs_run (2 : Fin 6) [3] (by simp) (by simp) A.reverse [] none
    (mk (pairs B ++ [false]) [] (pairs A.reverse ++ [false]) [false] [] []) (by simp [mk])
  have e4 : (fun k => if k = (2 : Fin 6) then ([] : List Bool) else if k ∈ [(3 : Fin 6)] then
      pairs A.reverse.reverse ++ mk (pairs B ++ [false]) [] (pairs A.reverse ++ [false]) [false] [] [] k
      else mk (pairs B ++ [false]) [] (pairs A.reverse ++ [false]) [false] [] [] k) =
      mk (pairs B ++ [false]) [] [] (pairs A ++ [false]) [] [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e4] at h4
  have h5 := Run.blk cont (none, mk (pairs B ++ [false]) [] [] (pairs A ++ [false]) [] [])
  rw [cont_run A B none [] [] [] []] at h5
  have h6 := loopS_run stp o1 o2 A B
  rw [show cst false = [] from rfl] at h6
  refine ⟨_, ?_, Run.seq h1 (Run.seq h2 (Run.seq h3 (Run.seq h4 (Run.seq h5 h6))))⟩
  simp only [mk, Finset.sum_const, Finset.card_range, smul_eq_mul] at *
  simp
  omega

def finS : BB 6 :=
  withCarry fun c => TMC.B.popA 3 (TMC.B.popA 0
    (TMC.B.pushC 1 false (.load (fun _ => some (sel c)) .done)))

theorem finS_run (c : Bool) (Q P : List Bool) :
    Blk.run (finS sel) (some false, mk [false] [] Q [false] (cst c) P) =
      (some (sel c), mk [] [false] Q [] [] P) := by
  cases c <;>
  · simp only [finS, withCarry, TMC.B.peekA, TMC.B.popA, TMC.B.pushC, Blk.run, cst, mk, accSat]
    simp
    funext k; fin_cases k <;> simp [Function.update_apply]

def progS : BP 6 :=
  .seq (preS stp o1 o2) (.seq (.blk (finS sel)) (.ite (accSat id) (pick 5 2) (pick 2 5)))

theorem progS_run (A B : List Bool) :
    ∃ t, t ≤ 4 * A.length + 12 * max A.length B.length + 20 ∧
    Run (progS stp o1 o2 sel) (none, mk (pairs A ++ false :: (pairs B ++ [false])) [] [] [] [] [])
      (none, mk [] (pairs (norm (if sel (st stp A B (max A.length B.length))
        then obits stp o1 A B (max A.length B.length) else obits stp o2 A B (max A.length B.length))) ++ [false])
        [] [] [] []) t := by
  obtain ⟨t1, ht1, h1⟩ := preS_run stp o1 o2 A B
  have h2 := Run.blk (finS sel) (some false, mk [false] [] (pairs (obits stp o2 A B (max A.length B.length))).reverse
    [false] (cst (st stp A B (max A.length B.length))) (pairs (obits stp o1 A B (max A.length B.length))).reverse)
  rw [finS_run] at h2
  have hl1 : (obits stp o1 A B (max A.length B.length)).length = max A.length B.length := by simp [obits]
  have hl2 : (obits stp o2 A B (max A.length B.length)).length = max A.length B.length := by simp [obits]
  cases hc : sel (st stp A B (max A.length B.length))
  · rw [hc] at h2
    obtain ⟨t3, ht3, h3⟩ := pick_run 2 5 (by decide) (by decide) (by decide)
      (obits stp o2 A B (max A.length B.length)) (some false)
      (mk [] [false] (pairs (obits stp o2 A B (max A.length B.length))).reverse [] []
        (pairs (obits stp o1 A B (max A.length B.length))).reverse) (by simp [mk]) (by simp [mk])
      (fun k h1 h2 h3 => by fin_cases k <;> simp_all [mk])
    refine ⟨_, ?_, Run.seq h1 (Run.seq h2 (Run.ite_f (by simp [accSat]) (Run.reto h3 ?_)))⟩
    · simp [mk] at ht3 ⊢; omega
    · simp only [Bool.false_eq_true, ite_false]
      congr 1; funext k; fin_cases k <;> simp [mk] <;> rfl
  · rw [hc] at h2
    obtain ⟨t3, ht3, h3⟩ := pick_run 5 2 (by decide) (by decide) (by decide)
      (obits stp o1 A B (max A.length B.length)) (some true)
      (mk [] [false] (pairs (obits stp o2 A B (max A.length B.length))).reverse [] []
        (pairs (obits stp o1 A B (max A.length B.length))).reverse) (by simp [mk]) (by simp [mk])
      (fun k h1 h2 h3 => by fin_cases k <;> simp_all [mk])
    refine ⟨_, ?_, Run.seq h1 (Run.seq h2 (Run.ite_t (by simp [accSat]) (Run.reto h3 ?_)))⟩
    · simp [mk] at ht3 ⊢; omega
    · simp only [ite_true]
      congr 1; funext k; fin_cases k <;> simp [mk] <;> rfl

/-- **Two-stream select transducers are polynomial-time `encodeNat` maps.** -/
theorem zipSel_polyTime (f : ℕ × ℕ → ℕ)
    (hf : ∀ p : ℕ × ℕ, f p =
      if sel (st stp (Nat.bits p.1) (Nat.bits p.2) (max (Nat.bits p.1).length (Nat.bits p.2).length))
      then val (obits stp o1 (Nat.bits p.1) (Nat.bits p.2) (max (Nat.bits p.1).length (Nat.bits p.2).length))
      else val (obits stp o2 (Nat.bits p.1) (Nat.bits p.2) (max (Nat.bits p.1).length (Nat.bits p.2).length))) :
    PEqualNP.Library.ComputableInPolyTime
      (fun p : ℕ × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.1 ++ PEqualNP.CircuitLowerBounds.encodeNat p.2)
      PEqualNP.CircuitLowerBounds.encodeNat f := by
  refine computableInPolyTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ (progS stp o1 o2 sel) 0 1 none
    (Equiv.refl _) (Equiv.refl _) (Polynomial.C 10 * Polynomial.X + Polynomial.C 40) (fun p => ?_)
  obtain ⟨t, ht, hr⟩ := progS_run stp o1 o2 sel (Nat.bits p.1) (Nat.bits p.2)
  refine ⟨t, ?_, ?_⟩
  · simp [PEqualNP.CircuitLowerBounds.encodeNat] at ht ⊢
    have h1 : (pairs (Nat.bits p.1)).length = 2 * (Nat.bits p.1).length := length_pairs _
    have h2 : (pairs (Nat.bits p.2)).length = 2 * (Nat.bits p.2).length := length_pairs _
    simp [pairs] at h1 h2
    omega
  · simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1]
    have hout : ∀ R, PEqualNP.CircuitLowerBounds.encodeNat (val R) = pairs (norm R) ++ [false] := by
      intro R; show pairs (Nat.bits _) ++ [false] = _; rw [bits_val_norm]
    rw [hf]
    split_ifs with hs
    · rw [hout]; convert hr using 3 <;> simp [hs, PEqualNP.CircuitLowerBounds.encodeNat, pairs]
    · rw [hout]; convert hr using 3 <;> simp [hs, PEqualNP.CircuitLowerBounds.encodeNat, pairs]

/-- `zipSel_polyTime` with its step bound kept explicit. -/
theorem zipSel_time (f : ℕ × ℕ → ℕ)
    (hf : ∀ p : ℕ × ℕ, f p =
      if sel (st stp (Nat.bits p.1) (Nat.bits p.2) (max (Nat.bits p.1).length (Nat.bits p.2).length))
      then val (obits stp o1 (Nat.bits p.1) (Nat.bits p.2) (max (Nat.bits p.1).length (Nat.bits p.2).length))
      else val (obits stp o2 (Nat.bits p.1) (Nat.bits p.2) (max (Nat.bits p.1).length (Nat.bits p.2).length))) :
    PEqualNP.Library.ComputableInTime
      (fun p : ℕ × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.1 ++ PEqualNP.CircuitLowerBounds.encodeNat p.2)
      PEqualNP.CircuitLowerBounds.encodeNat f (fun n => 10 * n + 40) := by
  refine computableInTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ (progS stp o1 o2 sel) 0 1 none
    (Equiv.refl _) (Equiv.refl _) (fun n => 10 * n + 40) (fun p => ?_)
  obtain ⟨t, ht, hr⟩ := progS_run stp o1 o2 sel (Nat.bits p.1) (Nat.bits p.2)
  refine ⟨t, ?_, ?_⟩
  · simp [PEqualNP.CircuitLowerBounds.encodeNat] at ht ⊢
    have h1 : (pairs (Nat.bits p.1)).length = 2 * (Nat.bits p.1).length := length_pairs _
    have h2 : (pairs (Nat.bits p.2)).length = 2 * (Nat.bits p.2).length := length_pairs _
    simp [pairs] at h1 h2
    omega
  · simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1]
    have hout : ∀ R, PEqualNP.CircuitLowerBounds.encodeNat (val R) = pairs (norm R) ++ [false] := by
      intro R; show pairs (Nat.bits _) ++ [false] = _; rw [bits_val_norm]
    rw [hf]
    split_ifs with hs
    · rw [hout]; convert hr using 3 <;> simp [hs, PEqualNP.CircuitLowerBounds.encodeNat, pairs]
    · rw [hout]; convert hr using 3 <;> simp [hs, PEqualNP.CircuitLowerBounds.encodeNat, pairs]

end TMC.ZipSel
end


-- ==== PEqualNP.TMC.Sub
section

/-! Truncated subtraction `a - b` on `encodeNat`, and bitwise OR. -/

namespace TMC.Sub
open TMC TMC.Add TMC.ZipNat TMC.Cmp TMC.ZipN

def bor (c x y : Bool) : Bool := (!x && y) || ((x == y) && c)
def dif (c x y : Bool) : Bool := xor (xor x y) c

theorem val_obits_succ (stp o : Bool → Bool → Bool → Bool) (A B : List Bool) (i : ℕ) :
    val (obits stp o A B (i + 1)) = val (obits stp o A B i) +
      2 ^ i * (o (st stp A B i) (hd0 (A.drop i)) (hd0 (B.drop i))).toNat := by
  simp only [obits, List.range_succ, List.map_append, List.map_cons, List.map_nil, val_append,
    List.length_map, List.length_range, val]
  ring

theorem val_obits_lt (stp o : Bool → Bool → Bool → Bool) (A B : List Bool) :
    ∀ i, val (obits stp o A B i) < 2 ^ i := by
  intro i
  induction i with
  | zero => simp [obits, val]
  | succ i ih =>
    rw [val_obits_succ, pow_succ]
    cases (o (st stp A B i) (hd0 (A.drop i)) (hd0 (B.drop i))) <;> simp <;> omega

theorem sub_inv (A B : List Bool) : ∀ i,
    val (A.take i) + 2 ^ i * (st bor A B i).toNat = val (B.take i) + val (obits bor dif A B i) := by
  intro i
  induction i with
  | zero => simp [st, obits, val]
  | succ i ih =>
    simp only [st, val_take_succ, val_obits_succ, pow_succ]
    generalize val (A.take i) = va at *
    generalize val (B.take i) = vb at *
    generalize val (obits bor dif A B i) = vo at *
    generalize 2 ^ i = P at *
    cases h : st bor A B i <;> rw [h] at ih <;>
      cases hd0 (A.drop i) <;> cases hd0 (B.drop i) <;> simp [bor, dif] at ih ⊢ <;> omega

theorem sub_polyTime : PEqualNP.Library.ComputableInPolyTime
    (fun p : ℕ × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.1 ++ PEqualNP.CircuitLowerBounds.encodeNat p.2)
    PEqualNP.CircuitLowerBounds.encodeNat (fun p => p.1 - p.2) := by
  refine zipN_polyTime bor dif (fun _ => []) id _ (by simp) (fun p => ?_)
  have hi := sub_inv (Nat.bits p.1) (Nat.bits p.2) (max (Nat.bits p.1).length (Nat.bits p.2).length)
  have hl := val_obits_lt bor dif (Nat.bits p.1) (Nat.bits p.2) (max (Nat.bits p.1).length (Nat.bits p.2).length)
  rw [val_take_len _ _ (le_max_left _ _), val_take_len _ _ (le_max_right _ _), val_bits, val_bits] at hi
  simp only [resN, List.append_nil, id]
  generalize val (obits bor dif (Nat.bits p.1) (Nat.bits p.2) _) = vo at *
  generalize 2 ^ _ = P at *
  cases h : st bor (Nat.bits p.1) (Nat.bits p.2) (max (Nat.bits p.1).length (Nat.bits p.2).length) <;>
    simp [h] at hi ⊢ <;> omega

/-- `sub_polyTime` with its step bound kept explicit. -/
theorem sub_time : PEqualNP.Library.ComputableInTime
    (fun p : ℕ × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.1 ++ PEqualNP.CircuitLowerBounds.encodeNat p.2)
    PEqualNP.CircuitLowerBounds.encodeNat (fun p => p.1 - p.2) (fun n => 10 * n + 40) := by
  refine zipN_time bor dif (fun _ => []) id _ (by simp) (fun p => ?_)
  have hi := sub_inv (Nat.bits p.1) (Nat.bits p.2) (max (Nat.bits p.1).length (Nat.bits p.2).length)
  have hl := val_obits_lt bor dif (Nat.bits p.1) (Nat.bits p.2) (max (Nat.bits p.1).length (Nat.bits p.2).length)
  rw [val_take_len _ _ (le_max_left _ _), val_take_len _ _ (le_max_right _ _), val_bits, val_bits] at hi
  simp only [resN, List.append_nil, id]
  generalize val (obits bor dif (Nat.bits p.1) (Nat.bits p.2) _) = vo at *
  generalize 2 ^ _ = P at *
  cases h : st bor (Nat.bits p.1) (Nat.bits p.2) (max (Nat.bits p.1).length (Nat.bits p.2).length) <;>
    simp [h] at hi ⊢ <;> omega

end TMC.Sub

#print axioms TMC.Sub.sub_polyTime
end


-- ==== PEqualNP.TMC.MaxMin
section

/-! `max` and `min` on `encodeNat`. -/

namespace TMC.MaxMin
open TMC TMC.Add TMC.ZipNat TMC.Cmp TMC.ZipN TMC.ZipSel TMC.Sub

theorem val_obits_fst (stp : Bool → Bool → Bool → Bool) (A B : List Bool) : ∀ i,
    val (obits stp (fun _ x _ => x) A B i) = val (A.take i) := by
  intro i; induction i with
  | zero => simp [obits, val]
  | succ i ih => rw [val_obits_succ, val_take_succ, ih]

theorem val_obits_snd (stp : Bool → Bool → Bool → Bool) (A B : List Bool) : ∀ i,
    val (obits stp (fun _ _ y => y) A B i) = val (B.take i) := by
  intro i; induction i with
  | zero => simp [obits, val]
  | succ i ih => rw [val_obits_succ, val_take_succ, ih]

theorem max_polyTime : PEqualNP.Library.ComputableInPolyTime
    (fun p : ℕ × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.1 ++ PEqualNP.CircuitLowerBounds.encodeNat p.2)
    PEqualNP.CircuitLowerBounds.encodeNat (fun p => max p.1 p.2) := by
  refine zipSel_polyTime gtStp (fun _ x _ => x) (fun _ _ y => y) id _ (fun p => ?_)
  rw [val_obits_fst, val_obits_snd, st_gt, val_take_len _ _ (le_max_left _ _),
    val_take_len _ _ (le_max_right _ _), val_bits, val_bits]
  by_cases h : p.2 < p.1 <;> simp [h] <;> omega

/-- `max_polyTime` with its step bound kept explicit. -/
theorem max_time : PEqualNP.Library.ComputableInTime
    (fun p : ℕ × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.1 ++ PEqualNP.CircuitLowerBounds.encodeNat p.2)
    PEqualNP.CircuitLowerBounds.encodeNat (fun p => max p.1 p.2) (fun n => 10 * n + 40) := by
  refine zipSel_time gtStp (fun _ x _ => x) (fun _ _ y => y) id _ (fun p => ?_)
  rw [val_obits_fst, val_obits_snd, st_gt, val_take_len _ _ (le_max_left _ _),
    val_take_len _ _ (le_max_right _ _), val_bits, val_bits]
  by_cases h : p.2 < p.1 <;> simp [h] <;> omega

theorem min_polyTime : PEqualNP.Library.ComputableInPolyTime
    (fun p : ℕ × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.1 ++ PEqualNP.CircuitLowerBounds.encodeNat p.2)
    PEqualNP.CircuitLowerBounds.encodeNat (fun p => min p.1 p.2) := by
  refine zipSel_polyTime gtStp (fun _ _ y => y) (fun _ x _ => x) id _ (fun p => ?_)
  rw [val_obits_fst, val_obits_snd, st_gt, val_take_len _ _ (le_max_left _ _),
    val_take_len _ _ (le_max_right _ _), val_bits, val_bits]
  by_cases h : p.2 < p.1 <;> simp [h] <;> omega

/-- `min_polyTime` with its step bound kept explicit. -/
theorem min_time : PEqualNP.Library.ComputableInTime
    (fun p : ℕ × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.1 ++ PEqualNP.CircuitLowerBounds.encodeNat p.2)
    PEqualNP.CircuitLowerBounds.encodeNat (fun p => min p.1 p.2) (fun n => 10 * n + 40) := by
  refine zipSel_time gtStp (fun _ _ y => y) (fun _ x _ => x) id _ (fun p => ?_)
  rw [val_obits_fst, val_obits_snd, st_gt, val_take_len _ _ (le_max_left _ _),
    val_take_len _ _ (le_max_right _ _), val_bits, val_bits]
  by_cases h : p.2 < p.1 <;> simp [h] <;> omega

end TMC.MaxMin

#print axioms TMC.MaxMin.max_polyTime
#print axioms TMC.MaxMin.min_polyTime
end


-- ==== PEqualNP.TMC.MulMath
section

/-! Arithmetic facts for binary shift-and-add multiplication. -/

namespace TMC.MulMath
open TMC TMC.AddBits TMC.Add TMC.Cmp TMC.ZipN

theorem val_addc : ∀ (c : Bool) (X Y : List Bool), val (addc c X Y) = val X + val Y + c.toNat
  | c, [], [] => by cases c <;> simp [addc, val]
  | c, x :: t, [] => by
    have := val_addc (x && c) t []
    simp only [addc, val] at this ⊢
    cases x <;> cases c <;> simp at this ⊢ <;> omega
  | c, [], y :: u => by
    have := val_addc (y && c) [] u
    simp only [addc, val] at this ⊢
    cases y <;> cases c <;> simp at this ⊢ <;> omega
  | c, x :: t, y :: u => by
    have := val_addc ((x && y) || (c && (x != y))) t u
    simp only [addc, val] at this ⊢
    cases x <;> cases y <;> cases c <;> simp at this ⊢ <;> omega

theorem length_addc : ∀ (c : Bool) (X Y : List Bool), (addc c X Y).length ≤ max X.length Y.length + 1
  | c, [], [] => by cases c <;> simp [addc]
  | c, x :: t, [] => by
    have := length_addc (x && c) t []
    simp only [addc, List.length_cons, List.length_nil] at this ⊢; omega
  | c, [], y :: u => by
    have := length_addc (y && c) [] u
    simp only [addc, List.length_cons, List.length_nil] at this ⊢; omega
  | c, x :: t, y :: u => by
    have := length_addc ((x && y) || (c && (x != y))) t u
    simp only [addc, List.length_cons] at this ⊢; omega

/-- shifted multiplicand after `i` rounds -/
def Bs (B : List Bool) (i : ℕ) : List Bool := List.replicate i false ++ B

/-- partial product after `i` rounds -/
def Ps (A B : List Bool) : ℕ → List Bool
  | 0 => []
  | i + 1 => if hd0 (A.drop i) then addc false (Ps A B i) (Bs B i) else Ps A B i

theorem val_Bs (B : List Bool) (i : ℕ) : val (Bs B i) = 2 ^ i * val B := by
  induction i with
  | zero => simp [Bs]
  | succ i ih =>
    simp only [Bs, List.replicate_succ, List.cons_append, val, Bool.toNat_false, zero_add] at ih ⊢
    rw [ih, pow_succ]; ring

theorem length_Bs (B : List Bool) (i : ℕ) : (Bs B i).length = i + B.length := by simp [Bs]

theorem val_Ps (A B : List Bool) : ∀ i, val (Ps A B i) = val (A.take i) * val B := by
  intro i
  induction i with
  | zero => simp [Ps, val]
  | succ i ih =>
    rw [val_take_succ]
    cases h : hd0 (A.drop i)
    · simp [Ps, h, ih]
    · simp [Ps, h, val_addc, ih, val_Bs]; ring

theorem length_Ps (A B : List Bool) : ∀ i, (Ps A B i).length ≤ i + B.length := by
  intro i
  induction i with
  | zero => simp [Ps]
  | succ i ih =>
    simp only [Ps]
    split_ifs
    · have := length_addc false (Ps A B i) (Bs B i)
      rw [length_Bs] at this
      omega
    · omega

end TMC.MulMath
end


-- ==== PEqualNP.TMC.MulPass
section

/-! The inner pass of multiplication, on 8 stacks: `P := P + Q`, with `P` on stack 5, `Q` on
stack 0 (saved to stack 6), result written reversed to stack 7, carry on stack 4. -/

namespace TMC.MulPass
open TMC Prog TMC.AddBits TMC.Add TMC.Cmp TMC.ZipN TMC.MulMath

def wTok (a : Fin 8) (k : Bool → BB 8) : BB 8 :=
  TMC.B.peekA a (.branch (accSat id) (TMC.B.popA a (TMC.B.popA a (.branch (accSat id) (k true) (k false))))
    (k false))

def cTok (a d : Fin 8) (k : Bool → BB 8) : BB 8 :=
  TMC.B.peekA a (.branch (accSat id) (TMC.B.popA a (TMC.B.popA a (TMC.B.pushC d true (TMC.B.pushA d
    (.branch (accSat id) (k true) (k false)))))) (k false))

def wCar (k : Bool → BB 8) : BB 8 :=
  TMC.B.peekA 4 (.branch (accSat id) (TMC.B.popA 4 (k true)) (k false))

def cont8 : BB 8 := TMC.B.peekA 5 (.branch (accSat id) .done (TMC.B.peekA 0 .done))

def leafM (x y c : Bool) : BB 8 :=
  TMC.B.pushC 7 true (TMC.B.pushC 7 (sbit x y c) (if maj x y c then TMC.B.pushC 4 true cont8 else cont8))

def bodyM : BB 8 := wTok 5 fun x => cTok 0 6 fun y => wCar fun c => leafM x y c

theorem cont8_run (P Q R : List Bool) (v : Option Bool) (S : BS 8)
    (h5 : S 5 = pairs P ++ [false]) (h0 : S 0 = pairs Q ++ false :: R) :
    Blk.run cont8 (v, S) = (accOf P Q, S) := by
  rcases P with _ | ⟨x, t⟩ <;> rcases Q with _ | ⟨y, u⟩ <;>
    simp [cont8, Blk.run, TMC.B.peekA, accSat, accOf, h5, h0]

/-- the stacks after one pass step -/
def stepS (P Q R : List Bool) (c : Bool) (S : BS 8) : BS 8 := fun k =>
  if k = 5 then pairs P.tail ++ [false]
  else if k = 0 then pairs Q.tail ++ false :: R
  else if k = 4 then cst (maj (hd0 P) (hd0 Q) c)
  else if k = 6 then (if Q = [] then [] else [hd0 Q, true]) ++ S 6
  else if k = 7 then sbit (hd0 P) (hd0 Q) c :: true :: S 7
  else S k

theorem bodyM_run (P Q R : List Bool) (c : Bool) (v : Option Bool) (S : BS 8)
    (h5 : S 5 = pairs P ++ [false]) (h0 : S 0 = pairs Q ++ false :: R) (h4 : S 4 = cst c)
    (hne : P ≠ [] ∨ Q ≠ []) :
    Blk.run bodyM (v, S) = (accOf P.tail Q.tail, stepS P Q R c S) := by
  rcases P with _ | ⟨x, t⟩ <;> rcases Q with _ | ⟨y, u⟩
  · simp at hne
  all_goals
    cases c <;> (try cases x) <;> (try cases y) <;>
    simp [bodyM, wTok, cTok, wCar, leafM, TMC.B.peekA, TMC.B.popA, TMC.B.pushC, TMC.B.pushA, Blk.run,
      h5, h0, h4, accSat, cst, sbit, maj, hd0, Function.update_apply] <;>
    (first
      | rw [cont8_run t u R _ _ (by simp [Function.update_apply, h5, h0]) (by simp [Function.update_apply, h5, h0])]
      | rw [cont8_run [] u R _ _ (by simp [Function.update_apply, h5, h0]) (by simp [Function.update_apply, h5, h0])]
      | rw [cont8_run t [] R _ _ (by simp [Function.update_apply, h5, h0]) (by simp [Function.update_apply, h5, h0])]) <;>
    (try (refine Prod.ext rfl ?_)) <;>
    (try (funext k; fin_cases k <;> simp [stepS, Function.update_apply, h0, h4, h5, cst, hd0, sbit, maj]))

/-- the stacks after `j` pass steps -/
def passS (P Q R : List Bool) (S : BS 8) (j : ℕ) : BS 8 := fun k =>
  if k = 5 then pairs (P.drop j) ++ [false]
  else if k = 0 then pairs (Q.drop j) ++ false :: R
  else if k = 4 then cst (cs false P Q j)
  else if k = 6 then (pairs (Q.take j)).reverse ++ S 6
  else if k = 7 then (pairs ((List.range j).map (ob false P Q))).reverse ++ S 7
  else S k

theorem take_succ_rev (Q : List Bool) (j : ℕ) :
    (if Q.length ≤ j then [] else [hd0 (Q.drop j), true]) ++ (pairs (Q.take j)).reverse =
      (pairs (Q.take (j + 1))).reverse := by
  by_cases h : Q.length ≤ j
  · rw [if_pos h, List.take_of_length_le h, List.take_of_length_le (by omega)]; rfl
  · rw [if_neg h]
    have hj : j < Q.length := by omega
    rw [List.take_succ, List.getElem?_eq_getElem hj, Option.toList_some, pairs_append]
    have : hd0 (Q.drop j) = Q[j] := by
      rw [hd0, List.headD_eq_head?_getD, List.head?_drop, List.getElem?_eq_getElem hj]; rfl
    simp [this]

theorem passS_succ (P Q R : List Bool) (S : BS 8) (j : ℕ) :
    stepS (P.drop j) (Q.drop j) R (cs false P Q j) (passS P Q R S j) = passS P Q R S (j + 1) := by
  funext k
  fin_cases k <;> simp only [stepS, passS] <;> simp [List.tail_drop, cs]
  · rw [← List.append_assoc, take_succ_rev]
  · simp [List.range_succ, pairs_append, ob]

theorem passLoop_run (P Q R : List Bool) (S : BS 8)
    (h5 : S 5 = pairs P ++ [false]) (h0 : S 0 = pairs Q ++ false :: R) (h4 : S 4 = []) :
    Run (.whil (accSat id) (.blk bodyM) : BP 8) (accOf P Q, S)
      (some false, passS P Q R S (max P.length Q.length))
      ((∑ i ∈ Finset.range (max P.length Q.length), (1 + 1)) + 1) := by
  let N := max P.length Q.length
  let F : ℕ → Option Bool × BS 8 := fun j => (accOf (P.drop j) (Q.drop j), passS P Q R S j)
  have key := Run.whil_iter (c := accSat id) (body := .blk bodyM) N F (fun _ => 1)
    (fun j hj => by
      have hne : P.drop j ≠ [] ∨ Q.drop j ≠ [] := by
        by_cases hP : j < P.length
        · left; simp; omega
        · right; simp; omega
      have h' : j < P.length ∨ j < Q.length := by simp only [N] at hj; omega
      refine ⟨by simp [F, accOf, accSat, h'], ?_⟩
      refine Run.reto (Run.blk _ (F j)) ?_
      simp only [F]
      rw [bodyM_run (P.drop j) (Q.drop j) R (cs false P Q j) _ _ (by simp [passS]) (by simp [passS])
        (by simp [passS]) hne, List.tail_drop, List.tail_drop, passS_succ])
    (by simp [F, N, accOf, accSat])
  have h0' : F 0 = (accOf P Q, S) := by
    simp only [F, List.drop_zero]
    congr 1
    funext k
    fin_cases k <;> simp [passS, h5, h0, h4, cs, cst]
  rw [← h0']
  refine Run.reto key ?_
  have hP : P.drop N = [] := List.drop_eq_nil_of_le (le_max_left _ _)
  have hQ : Q.drop N = [] := List.drop_eq_nil_of_le (le_max_right _ _)
  simp only [F, hP, hQ]
  rfl

def flush : BB 8 := wCar fun c => if c then TMC.B.pushC 7 true (TMC.B.pushC 7 true .done) else .done

def addP : BP 8 :=
  .seq (.blk cont8) (.seq (.whil (accSat id) (.blk bodyM)) (.seq (.blk flush)
    (.seq (moveTo 7 [5]) (moveTo 6 [0]))))

theorem addP_run (P Q R : List Bool) (v : Option Bool) (S : BS 8)
    (h5 : S 5 = pairs P ++ [false]) (h0 : S 0 = pairs Q ++ false :: R) (h4 : S 4 = [])
    (h6 : S 6 = []) (h7 : S 7 = []) :
    ∃ t, t ≤ 10 * max P.length Q.length + 12 ∧
      Run addP (v, S) (none, Function.update S 5 (pairs (addc false P Q) ++ [false])) t := by
  let N := max P.length Q.length
  have h1 := Run.blk cont8 (v, S)
  rw [cont8_run P Q R v S h5 h0] at h1
  have h2 := passLoop_run P Q R S h5 h0 h4
  have hP : P.drop N = [] := List.drop_eq_nil_of_le (le_max_left _ _)
  have hQ : Q.drop N = [] := List.drop_eq_nil_of_le (le_max_right _ _)
  have hQt : Q.take N = Q := List.take_of_length_le (le_max_right _ _)
  have hadd := addc_prefix false P Q N le_rfl
  rw [hP, hQ] at hadd
  -- flush
  have h3 := Run.blk flush (some false, passS P Q R S N)
  have e3 : Blk.run flush (some false, passS P Q R S N) =
      (if cs false P Q N then some true else none,
        fun k => if k = 4 then [] else if k = 7 then (pairs (addc false P Q)).reverse
          else passS P Q R S N k) := by
    rw [hadd]
    cases hc : cs false P Q N
    · simp only [flush, wCar, TMC.B.peekA, Blk.run]
      simp [passS, hc, cst, accSat, Blk.run]
      funext k; fin_cases k <;> simp [passS, hc, cst, h7, addc, pairs_append]
    · simp only [flush, wCar, TMC.B.peekA, TMC.B.popA, TMC.B.pushC, Blk.run]
      simp [passS, hc, cst, accSat, Blk.run]
      funext k; fin_cases k <;> simp [passS, hc, cst, h7, addc, pairs_append, Function.update_apply]
  rw [e3] at h3
  set S3 : BS 8 := fun k => if k = 4 then [] else if k = 7 then (pairs (addc false P Q)).reverse
          else passS P Q R S N k with hS3
  have h4' := moveTo_run (7 : Fin 8) [5] (by decide) (by simp) (if cs false P Q N then some true else none) S3
  set S4 := moveToS (7 : Fin 8) [5] S3 with hS4
  have h5' := moveTo_run (6 : Fin 8) [0] (by decide) (by simp) none S4
  refine ⟨_, ?_, Run.seq h1 (Run.seq h2 (Run.seq h3 (Run.seq h4' (Run.reto h5' ?_))))⟩
  · have hl := length_addc false P Q
    simp [hS4, hS3, moveToS, passS, hQt, h6] at *
    omega
  · congr 1
    funext k
    fin_cases k <;> simp [hS4, hS3, moveToS, passS, hQt, hP, hQ, h0, h4, h6, h7, cst,
      Function.update_apply] <;> simp [hc, cst]

end TMC.MulPass
end


-- ==== PEqualNP.TMC.Mul
section

/-! Binary multiplication on `encodeNat`, by shift-and-add (quadratic time). -/

namespace TMC.Mul
open TMC Prog TMC.AddBits TMC.Add TMC.Cmp TMC.ZipN TMC.MulMath TMC.MulPass

def mk8 (s0 s1 s2 s3 s4 s5 s6 s7 : List Bool) : BS 8 := ![s0, s1, s2, s3, s4, s5, s6, s7]

def popBit : BB 8 := TMC.B.popA 3 (TMC.B.popA 3 .done)
def shiftB : BB 8 := TMC.B.pushC 0 false (TMC.B.pushC 0 true (TMC.B.peekA 3 .done))

def obody : BP 8 := .seq (.blk popBit) (.seq (.ite (accSat id) addP (.blk .done)) (.blk shiftB))

def accA (A : List Bool) (i : ℕ) : Option Bool := (pairs (A.drop i) ++ [false]).head?

def oS (A B R : List Bool) (i : ℕ) : BS 8 :=
  mk8 (pairs (Bs B i) ++ false :: R) [] [] (pairs (A.drop i) ++ [false]) [] (pairs (Ps A B i) ++ [false]) [] []

theorem obody_run (A B R : List Bool) (i : ℕ) (hi : i < A.length) :
    ∃ t, t ≤ 10 * (A.length + B.length) + 20 ∧
      Run obody (accA A i, oS A B R i) (accA A (i + 1), oS A B R (i + 1)) t := by
  obtain ⟨a, rest, hd⟩ : ∃ a rest, A.drop i = a :: rest := by
    rcases h : A.drop i with _ | ⟨a, rest⟩
    · simp at h; omega
    · exact ⟨a, rest, rfl⟩
  have hrest : A.drop (i + 1) = rest := by rw [← List.tail_drop, hd]; rfl
  have ha : hd0 (A.drop i) = a := by rw [hd]; rfl
  let S1 := mk8 (pairs (Bs B i) ++ false :: R) [] [] (pairs rest ++ [false]) [] (pairs (Ps A B i) ++ [false]) [] []
  have h1 := Run.blk popBit (accA A i, oS A B R i)
  have e1 : Blk.run popBit (accA A i, oS A B R i) = (some a, S1) := by
    simp only [popBit, TMC.B.popA, Blk.run, oS, hd]
    simp
    refine ⟨by simp [mk8], ?_⟩
    funext k; fin_cases k <;> simp [mk8, S1, Function.update_apply]
  rw [e1] at h1
  let S2 := mk8 (pairs (Bs B i) ++ false :: R) [] [] (pairs rest ++ [false]) [] (pairs (Ps A B (i + 1)) ++ [false]) [] []
  have h2 : ∃ t, t ≤ 10 * (A.length + B.length) + 13 ∧
      Run (.ite (accSat id) addP (.blk .done) : BP 8) (some a, S1) (if a then none else some a, S2) t := by
    cases a
    · refine ⟨1 + 1, by omega, Run.ite_f (by simp [accSat]) ?_⟩
      have : S2 = S1 := by simp [S2, S1, Ps, ha]
      rw [this]; exact Run.blk _ _
    · obtain ⟨t, ht, hr⟩ := addP_run (Ps A B i) (Bs B i) R (some true) S1 (by simp [S1, mk8]) (by simp [S1, mk8])
        (by simp [S1, mk8]) (by simp [S1, mk8]) (by simp [S1, mk8])
      refine ⟨t + 1, ?_, Run.ite_t (by simp [accSat]) (Run.reto hr ?_)⟩
      · have h1 := length_Ps A B i
        have h2 := length_Bs B i
        have : max (Ps A B i).length (Bs B i).length ≤ A.length + B.length := by omega
        omega
      · simp only [ite_true]
        congr 1
        funext k; fin_cases k <;> simp [S1, S2, mk8, Ps, ha, Function.update_apply]
  obtain ⟨t2, ht2, h2⟩ := h2
  have h3 := Run.blk shiftB (if a then none else some a, S2)
  have e3 : Blk.run shiftB (if a then none else some a, S2) = (accA A (i + 1), oS A B R (i + 1)) := by
    simp only [shiftB, TMC.B.pushC, TMC.B.peekA, Blk.run]
    refine Prod.ext ?_ ?_
    · simp [accA, hrest, S2, mk8, Function.update_apply]
    · funext k; fin_cases k <;> simp [S2, oS, mk8, hrest, Bs, List.replicate_succ, Function.update_apply]
  rw [e3] at h3
  exact ⟨_, by omega, Run.seq h1 (Run.seq h2 h3)⟩

theorem outer_run (A B R : List Bool) :
    ∃ t, t ≤ A.length * (10 * (A.length + B.length) + 21) + 1 ∧
      Run (.whil (accSat id) obody : BP 8) (accA A 0, oS A B R 0) (accA A A.length, oS A B R A.length) t := by
  have hb : ∀ i, i < A.length → ∃ t, t ≤ 10 * (A.length + B.length) + 20 ∧
      Run obody (accA A i, oS A B R i) (accA A (i + 1), oS A B R (i + 1)) t := fun i hi => obody_run A B R i hi
  choose T hT hR using hb
  let T' : ℕ → ℕ := fun i => if h : i < A.length then T i h else 0
  have key := Run.whil_iter (c := accSat id) (body := obody) A.length (fun i => (accA A i, oS A B R i)) T'
    (fun i hi => by
      refine ⟨?_, ?_⟩
      · obtain ⟨a, rest, hd⟩ : ∃ a rest, A.drop i = a :: rest := by
          rcases h : A.drop i with _ | ⟨a, rest⟩
          · simp at h; omega
          · exact ⟨a, rest, rfl⟩
        simp [accA, hd, accSat]
      · simp only [T', dif_pos hi]; exact hR i hi)
    (by simp [accA, accSat])
  refine ⟨_, ?_, key⟩
  have hs : ∑ i ∈ Finset.range A.length, (T' i + 1) ≤
      ∑ i ∈ Finset.range A.length, (10 * (A.length + B.length) + 21) := by
    apply Finset.sum_le_sum
    intro i hi
    have hi' : i < A.length := Finset.mem_range.mp hi
    simp only [T', dif_pos hi']
    have := hT i hi'
    omega
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hs
  omega

def pre8 : BP 8 :=
  .seq (.blk (TMC.B.pushC 2 false .done)) (.seq (movePairs 0 [2]) (.seq (.blk (TMC.B.pushC 3 false .done))
    (.seq (movePairs 2 [3]) (.blk (TMC.B.pushC 5 false (TMC.B.peekA 3 .done))))))

theorem pre8_run (A B R : List Bool) :
    ∃ t, t ≤ 4 * A.length + 10 ∧
    Run pre8 (none, mk8 (pairs A ++ false :: (pairs B ++ false :: R)) [] [] [] [] [] [] [])
      (accA A 0, oS A B R 0) t := by
  have h1 := Run.blk (TMC.B.pushC 2 false .done : BB 8) (none, mk8 (pairs A ++ false :: (pairs B ++ false :: R)) [] [] [] [] [] [] [])
  have e1 : Blk.run (TMC.B.pushC 2 false .done : BB 8) (none, mk8 (pairs A ++ false :: (pairs B ++ false :: R)) [] [] [] [] [] [] []) =
      (none, mk8 (pairs A ++ false :: (pairs B ++ false :: R)) [] [false] [] [] [] [] []) := by
    simp only [TMC.B.pushC, Blk.run]; congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk8]
  rw [e1] at h1
  have h2 := movePairs_run (0 : Fin 8) [2] (by simp) (by simp) A (pairs B ++ false :: R) none
    (mk8 (pairs A ++ false :: (pairs B ++ false :: R)) [] [false] [] [] [] [] []) (by simp [mk8])
  have e2 : (fun k => if k = (0 : Fin 8) then pairs B ++ false :: R else if k ∈ [(2 : Fin 8)] then
      pairs A.reverse ++ mk8 (pairs A ++ false :: (pairs B ++ false :: R)) [] [false] [] [] [] [] [] k
      else mk8 (pairs A ++ false :: (pairs B ++ false :: R)) [] [false] [] [] [] [] [] k) =
      mk8 (pairs B ++ false :: R) [] (pairs A.reverse ++ [false]) [] [] [] [] [] := by
    funext k; fin_cases k <;> simp [mk8]
  rw [e2] at h2
  have h3 := Run.blk (TMC.B.pushC 3 false .done : BB 8) (none, mk8 (pairs B ++ false :: R) [] (pairs A.reverse ++ [false]) [] [] [] [] [])
  have e3 : Blk.run (TMC.B.pushC 3 false .done : BB 8) (none, mk8 (pairs B ++ false :: R) [] (pairs A.reverse ++ [false]) [] [] [] [] []) =
      (none, mk8 (pairs B ++ false :: R) [] (pairs A.reverse ++ [false]) [false] [] [] [] []) := by
    simp only [TMC.B.pushC, Blk.run]; congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk8]
  rw [e3] at h3
  have h4 := movePairs_run (2 : Fin 8) [3] (by simp) (by simp) A.reverse [] none
    (mk8 (pairs B ++ false :: R) [] (pairs A.reverse ++ [false]) [false] [] [] [] []) (by simp [mk8])
  have e4 : (fun k => if k = (2 : Fin 8) then ([] : List Bool) else if k ∈ [(3 : Fin 8)] then
      pairs A.reverse.reverse ++ mk8 (pairs B ++ false :: R) [] (pairs A.reverse ++ [false]) [false] [] [] [] [] k
      else mk8 (pairs B ++ false :: R) [] (pairs A.reverse ++ [false]) [false] [] [] [] [] k) =
      mk8 (pairs B ++ false :: R) [] [] (pairs A ++ [false]) [] [] [] [] := by
    funext k; fin_cases k <;> simp [mk8]
  rw [e4] at h4
  have h5 := Run.blk (TMC.B.pushC 5 false (TMC.B.peekA 3 .done) : BB 8) (none, mk8 (pairs B ++ false :: R) [] [] (pairs A ++ [false]) [] [] [] [])
  have e5 : Blk.run (TMC.B.pushC 5 false (TMC.B.peekA 3 .done) : BB 8)
      (none, mk8 (pairs B ++ false :: R) [] [] (pairs A ++ [false]) [] [] [] []) = (accA A 0, oS A B R 0) := by
    simp only [TMC.B.pushC, TMC.B.peekA, Blk.run]
    refine Prod.ext ?_ ?_
    · simp [accA, mk8, Function.update_apply]
    · funext k; fin_cases k <;> simp [oS, mk8, Bs, Ps, Function.update_apply]
  rw [e5] at h5
  refine ⟨_, ?_, Run.seq h1 (Run.seq h2 (Run.seq h3 (Run.seq h4 h5)))⟩
  simp
  omega

def fin8 : BP 8 :=
  .seq (.blk (TMC.B.popA 3 .done)) (.seq (movePairs 0 []) (.seq (moveTo 0 [2]) (.seq (moveTo 2 [1])
    (.seq (.blk (TMC.B.pushC 1 false .done)) (.seq (moveTo 5 [7])
    (.seq (.blk (TMC.B.popA 7 (TMC.B.peekA 7 .done))) (.seq (.whil (accSat (fun b => !b)) (.blk (stripB 7)))
      (moveTo 7 [1]))))))))

theorem fin8_run (Bq R P : List Bool) :
    ∃ t, t ≤ 2 * Bq.length + 4 * R.length + 10 * P.length + 30 ∧
    Run fin8 (some false, mk8 (pairs Bq ++ false :: R) [] [] [false] [] (pairs P ++ [false]) [] [])
      (none, mk8 [] (pairs (norm P) ++ false :: R) [] [] [] [] [] []) t := by
  have h1 := Run.blk (TMC.B.popA 3 .done : BB 8) (some false, mk8 (pairs Bq ++ false :: R) [] [] [false] [] (pairs P ++ [false]) [] [])
  have e1 : Blk.run (TMC.B.popA 3 .done : BB 8) (some false, mk8 (pairs Bq ++ false :: R) [] [] [false] [] (pairs P ++ [false]) [] []) =
      (some false, mk8 (pairs Bq ++ false :: R) [] [] [] [] (pairs P ++ [false]) [] []) := by
    simp only [TMC.B.popA, Blk.run]
    refine Prod.ext (by simp [mk8]) ?_
    funext k; fin_cases k <;> simp [mk8, Function.update_apply]
  rw [e1] at h1
  have h2 := movePairs_run (0 : Fin 8) [] (by simp) (by simp) Bq R (some false)
    (mk8 (pairs Bq ++ false :: R) [] [] [] [] (pairs P ++ [false]) [] []) (by simp [mk8])
  have e2 : (fun k => if k = (0 : Fin 8) then R else if k ∈ ([] : List (Fin 8)) then
      pairs Bq.reverse ++ mk8 (pairs Bq ++ false :: R) [] [] [] [] (pairs P ++ [false]) [] [] k
      else mk8 (pairs Bq ++ false :: R) [] [] [] [] (pairs P ++ [false]) [] [] k) =
      mk8 R [] [] [] [] (pairs P ++ [false]) [] [] := by
    funext k; fin_cases k <;> simp [mk8]
  rw [e2] at h2
  have h3 := moveTo_run (0 : Fin 8) [2] (by simp) (by simp) none (mk8 R [] [] [] [] (pairs P ++ [false]) [] [])
  have e3 : moveToS (0 : Fin 8) [2] (mk8 R [] [] [] [] (pairs P ++ [false]) [] []) =
      mk8 [] [] R.reverse [] [] (pairs P ++ [false]) [] [] := by
    funext k; fin_cases k <;> simp [moveToS, mk8]
  rw [e3] at h3
  have h4 := moveTo_run (2 : Fin 8) [1] (by simp) (by simp) none (mk8 [] [] R.reverse [] [] (pairs P ++ [false]) [] [])
  have e4 : moveToS (2 : Fin 8) [1] (mk8 [] [] R.reverse [] [] (pairs P ++ [false]) [] []) =
      mk8 [] R [] [] [] (pairs P ++ [false]) [] [] := by
    funext k; fin_cases k <;> simp [moveToS, mk8]
  rw [e4] at h4
  have h5 := Run.blk (TMC.B.pushC 1 false .done : BB 8) (none, mk8 [] R [] [] [] (pairs P ++ [false]) [] [])
  have e5 : Blk.run (TMC.B.pushC 1 false .done : BB 8) (none, mk8 [] R [] [] [] (pairs P ++ [false]) [] []) =
      (none, mk8 [] (false :: R) [] [] [] (pairs P ++ [false]) [] []) := by
    simp only [TMC.B.pushC, Blk.run]; congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk8]
  rw [e5] at h5
  have h6 := moveTo_run (5 : Fin 8) [7] (by simp) (by simp) none (mk8 [] (false :: R) [] [] [] (pairs P ++ [false]) [] [])
  have e6 : moveToS (5 : Fin 8) [7] (mk8 [] (false :: R) [] [] [] (pairs P ++ [false]) [] []) =
      mk8 [] (false :: R) [] [] [] [] [] (false :: (pairs P).reverse) := by
    funext k; fin_cases k <;> simp [moveToS, mk8]
  rw [e6] at h6
  have h7 := Run.blk (TMC.B.popA 7 (TMC.B.peekA 7 .done) : BB 8) (none, mk8 [] (false :: R) [] [] [] [] [] (false :: (pairs P).reverse))
  have e7 : Blk.run (TMC.B.popA 7 (TMC.B.peekA 7 .done) : BB 8) (none, mk8 [] (false :: R) [] [] [] [] [] (false :: (pairs P).reverse)) =
      ((mk8 [] (false :: R) [] [] [] [] [] (pairs P).reverse 7).head?, mk8 [] (false :: R) [] [] [] [] [] (pairs P).reverse) := by
    simp only [TMC.B.popA, TMC.B.peekA, Blk.run]
    have : Function.update (mk8 [] (false :: R) [] [] [] [] [] (false :: (pairs P).reverse)) 7
        (mk8 [] (false :: R) [] [] [] [] [] (false :: (pairs P).reverse) 7).tail = mk8 [] (false :: R) [] [] [] [] [] (pairs P).reverse := by
      funext k; fin_cases k <;> simp [mk8, Function.update_apply]
    rw [this]
  rw [e7] at h7
  obtain ⟨v8, t8, ht8, h8⟩ := strip_run (7 : Fin 8) P.reverse (mk8 [] (false :: R) [] [] [] [] [] (pairs P).reverse)
    (by simp [mk8, pairs_reverse])
  have hnorm : (P.reverse.dropWhile (fun b => !b)).flatMap (fun x => [x, true]) = (pairs (norm P)).reverse := by
    rw [pairs_reverse]; unfold ZipN.norm; rw [List.reverse_reverse]
  rw [hnorm] at h8
  have h9 := moveTo_run (7 : Fin 8) [1] (by simp) (by simp) v8
    (Function.update (mk8 [] (false :: R) [] [] [] [] [] (pairs P).reverse) 7 (pairs (norm P)).reverse)
  refine ⟨_, ?_, Run.seq h1 (Run.seq h2 (Run.seq h3 (Run.seq h4 (Run.seq h5 (Run.seq h6 (Run.seq h7
    (Run.seq h8 (Run.reto h9 ?_))))))))⟩
  · have hnl : (norm P).length ≤ P.length := by
      simp only [ZipN.norm, List.length_reverse]
      exact (List.length_dropWhile_le _ _).trans (by simp)
    simp [mk8] at ht8 ⊢
    omega
  · congr 1
    funext k; fin_cases k <;> simp [moveToS, mk8, Function.update_apply]

def mulProg : BP 8 := .seq pre8 (.seq (.whil (accSat id) obody) fin8)

theorem initS8_0 (s : List Bool) : Prog.initS (Γ := fun _ : Fin 8 => Bool) 0 s = mk8 s [] [] [] [] [] [] [] := by
  funext k; fin_cases k <;> simp [Prog.initS, mk8]

theorem initS8_1 (s : List Bool) : Prog.initS (Γ := fun _ : Fin 8 => Bool) 1 s = mk8 [] s [] [] [] [] [] [] := by
  funext k; fin_cases k <;> simp [Prog.initS, mk8]

theorem mulProg_run (A B R : List Bool) :
    ∃ t, t ≤ A.length * (10 * (A.length + B.length) + 21) + 18 * (A.length + B.length) + 4 * R.length + 60 ∧
    Run mulProg (none, mk8 (pairs A ++ false :: (pairs B ++ false :: R)) [] [] [] [] [] [] [])
      (none, mk8 [] (pairs (norm (Ps A B A.length)) ++ false :: R) [] [] [] [] [] []) t := by
  obtain ⟨t1, ht1, h1⟩ := pre8_run A B R
  obtain ⟨t2, ht2, h2⟩ := outer_run A B R
  obtain ⟨t3, ht3, h3⟩ := fin8_run (Bs B A.length) R (Ps A B A.length)
  have hs : oS A B R A.length = mk8 (pairs (Bs B A.length) ++ false :: R) [] [] [false] [] (pairs (Ps A B A.length) ++ [false]) [] [] := by
    simp [oS]
  have ha : accA A A.length = some false := by simp [accA]
  rw [hs, ha] at h2
  refine ⟨_, ?_, Run.seq h1 (Run.seq h2 h3)⟩
  have := length_Ps A B A.length
  have := length_Bs B A.length
  nlinarith

/-- **Binary multiplication is polynomial-time on `encodeNat`.** -/
theorem mul_polyTime : PEqualNP.Library.ComputableInPolyTime
    (fun p : ℕ × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.1 ++ PEqualNP.CircuitLowerBounds.encodeNat p.2)
    PEqualNP.CircuitLowerBounds.encodeNat (fun p => p.1 * p.2) := by
  refine computableInPolyTime (Γ := fun _ : Fin 8 => Bool) (σ := Option Bool) _ _ _ mulProg 0 1 none
    (Equiv.refl _) (Equiv.refl _)
    (Polynomial.C 10 * Polynomial.X ^ 2 + Polynomial.C 60 * Polynomial.X + Polynomial.C 70) (fun p => ?_)
  obtain ⟨t, ht, hr⟩ := mulProg_run (Nat.bits p.1) (Nat.bits p.2) []
  simp only [List.length_nil, mul_zero, add_zero] at ht
  refine ⟨t, ?_, ?_⟩
  · simp [PEqualNP.CircuitLowerBounds.encodeNat]
    have h1 : (pairs (Nat.bits p.1)).length = 2 * (Nat.bits p.1).length := length_pairs _
    have h2 : (pairs (Nat.bits p.2)).length = 2 * (Nat.bits p.2).length := length_pairs _
    simp [pairs] at h1 h2
    rw [h1, h2]
    nlinarith
  · simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS8_0, initS8_1]
    have hv : val (Ps (Nat.bits p.1) (Nat.bits p.2) (Nat.bits p.1).length) = p.1 * p.2 := by
      rw [val_Ps, List.take_of_length_le le_rfl, val_bits, val_bits]
    have hout : PEqualNP.CircuitLowerBounds.encodeNat (p.1 * p.2) =
        pairs (norm (Ps (Nat.bits p.1) (Nat.bits p.2) (Nat.bits p.1).length)) ++ [false] := by
      rw [← hv]; show pairs (Nat.bits _) ++ [false] = _; rw [bits_val_norm]
    rw [hout]
    convert hr using 3
    simp [PEqualNP.CircuitLowerBounds.encodeNat, pairs]

/-- `mul_polyTime` with its step bound kept explicit. -/
theorem mul_time : PEqualNP.Library.ComputableInTime
    (fun p : ℕ × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.1 ++ PEqualNP.CircuitLowerBounds.encodeNat p.2)
    PEqualNP.CircuitLowerBounds.encodeNat (fun p => p.1 * p.2) (fun n => 10 * n ^ 2 + 60 * n + 70) := by
  refine computableInTime (Γ := fun _ : Fin 8 => Bool) (σ := Option Bool) _ _ _ mulProg 0 1 none
    (Equiv.refl _) (Equiv.refl _)
    (fun n => 10 * n ^ 2 + 60 * n + 70) (fun p => ?_)
  obtain ⟨t, ht, hr⟩ := mulProg_run (Nat.bits p.1) (Nat.bits p.2) []
  simp only [List.length_nil, mul_zero, add_zero] at ht
  refine ⟨t, ?_, ?_⟩
  · simp [PEqualNP.CircuitLowerBounds.encodeNat]
    have h1 : (pairs (Nat.bits p.1)).length = 2 * (Nat.bits p.1).length := length_pairs _
    have h2 : (pairs (Nat.bits p.2)).length = 2 * (Nat.bits p.2).length := length_pairs _
    simp [pairs] at h1 h2
    rw [h1, h2]
    nlinarith
  · simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS8_0, initS8_1]
    have hv : val (Ps (Nat.bits p.1) (Nat.bits p.2) (Nat.bits p.1).length) = p.1 * p.2 := by
      rw [val_Ps, List.take_of_length_le le_rfl, val_bits, val_bits]
    have hout : PEqualNP.CircuitLowerBounds.encodeNat (p.1 * p.2) =
        pairs (norm (Ps (Nat.bits p.1) (Nat.bits p.2) (Nat.bits p.1).length)) ++ [false] := by
      rw [← hv]; show pairs (Nat.bits _) ++ [false] = _; rw [bits_val_norm]
    rw [hout]
    convert hr using 3
    simp [PEqualNP.CircuitLowerBounds.encodeNat, pairs]

open PEqualNP.CircuitLowerBounds in
/-- **Calculator multiplication**: `(a, b, r) ↦ (a * b, r)`. -/
theorem mulR_polyTime : PEqualNP.Library.ComputableInPolyTime
    (fun p : ℕ × ℕ × List Bool => encodeNat p.1 ++ encodeNat p.2.1 ++ p.2.2)
    (fun q : ℕ × List Bool => encodeNat q.1 ++ q.2) (fun p => (p.1 * p.2.1, p.2.2)) := by
  refine computableInPolyTime (Γ := fun _ : Fin 8 => Bool) (σ := Option Bool) _ _ _ mulProg 0 1 none
    (Equiv.refl _) (Equiv.refl _)
    (Polynomial.C 10 * Polynomial.X ^ 2 + Polynomial.C 60 * Polynomial.X + Polynomial.C 70) (fun p => ?_)
  obtain ⟨t, ht, hr⟩ := mulProg_run (Nat.bits p.1) (Nat.bits p.2.1) p.2.2
  refine ⟨t, ?_, ?_⟩
  · simp [encodeNat]
    have h1 : (pairs (Nat.bits p.1)).length = 2 * (Nat.bits p.1).length := length_pairs _
    have h2 : (pairs (Nat.bits p.2.1)).length = 2 * (Nat.bits p.2.1).length := length_pairs _
    simp [pairs] at h1 h2
    rw [h1, h2]
    nlinarith
  · simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS8_0, initS8_1]
    have hv : val (Ps (Nat.bits p.1) (Nat.bits p.2.1) (Nat.bits p.1).length) = p.1 * p.2.1 := by
      rw [val_Ps, List.take_of_length_le le_rfl, val_bits, val_bits]
    have hout : encodeNat (p.1 * p.2.1) =
        pairs (norm (Ps (Nat.bits p.1) (Nat.bits p.2.1) (Nat.bits p.1).length)) ++ [false] := by
      rw [← hv]; show pairs (Nat.bits _) ++ [false] = _; rw [bits_val_norm]
    rw [hout]
    convert hr using 3
    · simp [encodeNat, pairs]
    · simp

open PEqualNP.CircuitLowerBounds in
/-- `mulR_polyTime` with its step bound kept explicit. -/
theorem mulR_time : PEqualNP.Library.ComputableInTime
    (fun p : ℕ × ℕ × List Bool => encodeNat p.1 ++ encodeNat p.2.1 ++ p.2.2)
    (fun q : ℕ × List Bool => encodeNat q.1 ++ q.2) (fun p => (p.1 * p.2.1, p.2.2)) (fun n => 10 * n ^ 2 + 60 * n + 70) := by
  refine computableInTime (Γ := fun _ : Fin 8 => Bool) (σ := Option Bool) _ _ _ mulProg 0 1 none
    (Equiv.refl _) (Equiv.refl _)
    (fun n => 10 * n ^ 2 + 60 * n + 70) (fun p => ?_)
  obtain ⟨t, ht, hr⟩ := mulProg_run (Nat.bits p.1) (Nat.bits p.2.1) p.2.2
  refine ⟨t, ?_, ?_⟩
  · simp [encodeNat]
    have h1 : (pairs (Nat.bits p.1)).length = 2 * (Nat.bits p.1).length := length_pairs _
    have h2 : (pairs (Nat.bits p.2.1)).length = 2 * (Nat.bits p.2.1).length := length_pairs _
    simp [pairs] at h1 h2
    rw [h1, h2]
    nlinarith
  · simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS8_0, initS8_1]
    have hv : val (Ps (Nat.bits p.1) (Nat.bits p.2.1) (Nat.bits p.1).length) = p.1 * p.2.1 := by
      rw [val_Ps, List.take_of_length_le le_rfl, val_bits, val_bits]
    have hout : encodeNat (p.1 * p.2.1) =
        pairs (norm (Ps (Nat.bits p.1) (Nat.bits p.2.1) (Nat.bits p.1).length)) ++ [false] := by
      rw [← hv]; show pairs (Nat.bits _) ++ [false] = _; rw [bits_val_norm]
    rw [hout]
    convert hr using 3
    · simp [encodeNat, pairs]
    · simp

end TMC.Mul

#print axioms TMC.Mul.mulR_polyTime

#print axioms TMC.Mul.mul_polyTime
end


-- ==== PEqualNP.TMC.Calc
section

/-! A stack calculator: operations act on the top numbers of `encodeNat a ++ encodeNat b ++ rest`
and pass `rest` through, so `comp_polyTime` chains them into any fixed arithmetic expression. -/

namespace TMC.Calc
open TMC Prog TMC.AddBits TMC.Add TMC.ZipNat TMC.Cmp TMC.ZipN

variable (stp o : Bool → Bool → Bool → Bool) (fe : Bool → List Bool) (clr : Bool → Bool)

theorem preNR_run (A B R : List Bool) :
    ∃ t, t ≤ 4 * A.length + 2 * max A.length B.length + 10 ∧
    Run (preN stp o) (none, mk (pairs A ++ false :: (pairs B ++ false :: R)) [] [] [] [] [])
      (some false, mk (false :: R) [] [] [false] (cst (st stp A B (max A.length B.length)))
        (pairs (obits stp o A B (max A.length B.length))).reverse) t := by
  have h1 := Run.blk (TMC.B.pushC 2 false .done : BB 6) (none, mk (pairs A ++ false :: (pairs B ++ false :: R)) [] [] [] [] [])
  have e1 : Blk.run (TMC.B.pushC 2 false .done : BB 6) (none, mk (pairs A ++ false :: (pairs B ++ false :: R)) [] [] [] [] []) =
      (none, mk (pairs A ++ false :: (pairs B ++ false :: R)) [] [false] [] [] []) := by
    simp only [TMC.B.pushC, Blk.run]; congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e1] at h1
  have h2 := movePairs_run (0 : Fin 6) [2] (by simp) (by simp) A (pairs B ++ false :: R) none
    (mk (pairs A ++ false :: (pairs B ++ false :: R)) [] [false] [] [] []) (by simp [mk])
  have e2 : (fun k => if k = (0 : Fin 6) then pairs B ++ false :: R else if k ∈ [(2 : Fin 6)] then
      pairs A.reverse ++ mk (pairs A ++ false :: (pairs B ++ false :: R)) [] [false] [] [] [] k
      else mk (pairs A ++ false :: (pairs B ++ false :: R)) [] [false] [] [] [] k) =
      mk (pairs B ++ false :: R) [] (pairs A.reverse ++ [false]) [] [] [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e2] at h2
  have h3 := Run.blk (TMC.B.pushC 3 false .done : BB 6) (none, mk (pairs B ++ false :: R) [] (pairs A.reverse ++ [false]) [] [] [])
  have e3 : Blk.run (TMC.B.pushC 3 false .done : BB 6) (none, mk (pairs B ++ false :: R) [] (pairs A.reverse ++ [false]) [] [] []) =
      (none, mk (pairs B ++ false :: R) [] (pairs A.reverse ++ [false]) [false] [] []) := by
    simp only [TMC.B.pushC, Blk.run]; congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e3] at h3
  have h4 := movePairs_run (2 : Fin 6) [3] (by simp) (by simp) A.reverse [] none
    (mk (pairs B ++ false :: R) [] (pairs A.reverse ++ [false]) [false] [] []) (by simp [mk])
  have e4 : (fun k => if k = (2 : Fin 6) then ([] : List Bool) else if k ∈ [(3 : Fin 6)] then
      pairs A.reverse.reverse ++ mk (pairs B ++ false :: R) [] (pairs A.reverse ++ [false]) [false] [] [] k
      else mk (pairs B ++ false :: R) [] (pairs A.reverse ++ [false]) [false] [] [] k) =
      mk (pairs B ++ false :: R) [] [] (pairs A ++ [false]) [] [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e4] at h4
  have h5 := Run.blk cont (none, mk (pairs B ++ false :: R) [] [] (pairs A ++ [false]) [] [])
  rw [cont_run A B none [] [] [] []] at h5
  have h6 := loopZ_run stp (outT o) A B (R := R)
  rw [show cst false = [] from rfl, outZ_T] at h6
  refine ⟨_, ?_, Run.seq h1 (Run.seq h2 (Run.seq h3 (Run.seq h4 (Run.seq h5 h6))))⟩
  simp only [mk, Finset.sum_const, Finset.card_range, smul_eq_mul] at *
  simp
  omega


def finNR : BB 6 :=
  withCarry fun c => pushL 5 (pairs (fe c)) (TMC.B.popA 3 (TMC.B.popA 0
    (if clr c then TMC.B.pushC 4 true .done else .done)))

theorem finNR_run (c : Bool) (R P : List Bool) :
    Blk.run (finNR fe clr) (some false, mk (false :: R) [] [] [false] (cst c) P) =
      (some false, mk R [] [] [] (cst (clr c)) ((pairs (fe c)).reverse ++ P)) := by
  cases c <;> cases h : clr false <;> cases h' : clr true <;>
  · simp only [finNR, withCarry, TMC.B.peekA, TMC.B.popA, TMC.B.pushC, Blk.run, run_pushL, cst, mk, accSat, h, h']
    simp [Blk.run]
    funext k; fin_cases k <;> simp [Function.update_apply]

def tailNR : BP 6 :=
  .seq (moveTo 0 [2]) (.seq (moveTo 2 [1]) (.seq (.blk (TMC.B.pushC 1 false (TMC.B.peekA 4 .done)))
    (.seq (.ite (accSat id) (.seq (.blk (TMC.B.popA 4 .done)) (moveTo 5 []))
      (.seq (.blk (TMC.B.peekA 5 .done)) (.whil (accSat (fun b => !b)) (.blk (stripB 5)))))
      (moveTo 5 [1]))))

theorem tailNR_run (f : Bool) (R Q : List Bool) :
    ∃ t, t ≤ 4 * R.length + 6 * Q.length + 14 ∧
    Run tailNR (some false, mk R [] [] [] (cst f) (pairs Q).reverse)
      (none, mk [] (pairs (if f then [] else norm Q) ++ false :: R) [] [] [] []) t := by
  have h1 := moveTo_run (0 : Fin 6) [2] (by simp) (by simp) (some false) (mk R [] [] [] (cst f) (pairs Q).reverse)
  have e1 : moveToS (0 : Fin 6) [2] (mk R [] [] [] (cst f) (pairs Q).reverse) = mk [] [] R.reverse [] (cst f) (pairs Q).reverse := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e1] at h1
  have h2 := moveTo_run (2 : Fin 6) [1] (by simp) (by simp) none (mk [] [] R.reverse [] (cst f) (pairs Q).reverse)
  have e2 : moveToS (2 : Fin 6) [1] (mk [] [] R.reverse [] (cst f) (pairs Q).reverse) = mk [] R [] [] (cst f) (pairs Q).reverse := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e2] at h2
  have h3 := Run.blk (TMC.B.pushC 1 false (TMC.B.peekA 4 .done) : BB 6) (none, mk [] R [] [] (cst f) (pairs Q).reverse)
  have e3 : Blk.run (TMC.B.pushC 1 false (TMC.B.peekA 4 .done) : BB 6) (none, mk [] R [] [] (cst f) (pairs Q).reverse) =
      ((cst f).head?, mk [] (false :: R) [] [] (cst f) (pairs Q).reverse) := by
    simp only [TMC.B.pushC, TMC.B.peekA, Blk.run]
    refine Prod.ext (by simp [mk]) ?_
    funext k; fin_cases k <;> simp [mk, Function.update_apply]
  rw [e3] at h3
  have hnl : (norm Q).length ≤ Q.length := by
    simp only [ZipN.norm, List.length_reverse]
    exact (List.length_dropWhile_le _ _).trans (by simp)
  cases f
  · obtain ⟨v, t4, ht4, h4⟩ := strip_run (5 : Fin 6) Q.reverse (mk [] (false :: R) [] [] [] (pairs Q).reverse)
      (by simp [mk, pairs_reverse])
    have hnorm : (Q.reverse.dropWhile (fun b => !b)).flatMap (fun x => [x, true]) = (pairs (norm Q)).reverse := by
      rw [pairs_reverse]; unfold ZipN.norm; rw [List.reverse_reverse]
    rw [hnorm] at h4
    have hb := Run.blk (TMC.B.peekA 5 .done : BB 6) (none, mk [] (false :: R) [] [] [] (pairs Q).reverse)
    have eb : Blk.run (TMC.B.peekA 5 .done : BB 6) (none, mk [] (false :: R) [] [] [] (pairs Q).reverse) =
        ((mk [] (false :: R) [] [] [] (pairs Q).reverse 5).head?, mk [] (false :: R) [] [] [] (pairs Q).reverse) := rfl
    rw [eb] at hb
    have h5 := moveTo_run (5 : Fin 6) [1] (by simp) (by simp) v
      (Function.update (mk [] (false :: R) [] [] [] (pairs Q).reverse) 5 (pairs (norm Q)).reverse)
    refine ⟨_, ?_, Run.seq h1 (Run.seq h2 (Run.seq h3 (Run.seq (Run.ite_f (by simp [cst, accSat])
      (Run.seq hb h4)) (Run.reto h5 ?_))))⟩
    · simp [mk] at ht4 ⊢; omega
    · simp only [Bool.false_eq_true, ite_false]
      congr 1; funext k; fin_cases k <;> simp [moveToS, mk, Function.update_apply]
  · have hb := Run.blk (TMC.B.popA 4 .done : BB 6) (some true, mk [] (false :: R) [] [] (cst true) (pairs Q).reverse)
    have eb : Blk.run (TMC.B.popA 4 .done : BB 6) (some true, mk [] (false :: R) [] [] (cst true) (pairs Q).reverse) =
        (some true, mk [] (false :: R) [] [] [] (pairs Q).reverse) := by
      simp only [TMC.B.popA, Blk.run]
      refine Prod.ext (by simp [mk, cst]) ?_
      funext k; fin_cases k <;> simp [mk, cst, Function.update_apply]
    rw [eb] at hb
    have h4 := moveTo_run (5 : Fin 6) [] (by simp) (by simp) (some true) (mk [] (false :: R) [] [] [] (pairs Q).reverse)
    have e4 : moveToS (5 : Fin 6) [] (mk [] (false :: R) [] [] [] (pairs Q).reverse) = mk [] (false :: R) [] [] [] [] := by
      funext k; fin_cases k <;> simp [moveToS, mk]
    rw [e4] at h4
    have h5 := moveTo_run (5 : Fin 6) [1] (by simp) (by simp) none (mk [] (false :: R) [] [] [] [])
    refine ⟨_, ?_, Run.seq h1 (Run.seq h2 (Run.seq h3 (Run.seq (Run.ite_t (by simp [cst, accSat])
      (Run.seq hb h4)) (Run.reto h5 ?_))))⟩
    · simp [mk]; omega
    · simp only [ite_true]
      congr 1; funext k; fin_cases k <;> simp [moveToS, mk]

def progNR : BP 6 := .seq (preN stp o) (.seq (.blk (finNR fe clr)) tailNR)

theorem progNR_run (A B R : List Bool) (hfe : ∀ c, (fe c).length ≤ 1) :
    ∃ t, t ≤ 4 * A.length + 8 * max A.length B.length + 4 * R.length + 31 ∧
    Run (progNR stp o fe clr) (none, mk (pairs A ++ false :: (pairs B ++ false :: R)) [] [] [] [] [])
      (none, mk [] (pairs (if clr (st stp A B (max A.length B.length)) then [] else norm (resN stp o fe A B))
        ++ false :: R) [] [] [] []) t := by
  obtain ⟨t1, ht1, h1⟩ := preNR_run stp o A B R
  have h2 := Run.blk (finNR fe clr) (some false, mk (false :: R) [] [] [false] (cst (st stp A B (max A.length B.length)))
    (pairs (obits stp o A B (max A.length B.length))).reverse)
  rw [finNR_run, ← List.reverse_append, ← pairs_append,
    show obits stp o A B (max A.length B.length) ++ fe (st stp A B (max A.length B.length)) =
      resN stp o fe A B from rfl] at h2
  obtain ⟨t3, ht3, h3⟩ := tailNR_run (clr (st stp A B (max A.length B.length))) R (resN stp o fe A B)
  have hlen : (resN stp o fe A B).length ≤ max A.length B.length + 1 := by
    have := hfe (st stp A B (max A.length B.length)); simp [resN, obits]; omega
  exact ⟨_, by omega, Run.seq h1 (Run.seq h2 h3)⟩

open PEqualNP.CircuitLowerBounds in
/-- **Calculator form of the normalized transducer**: acts on the top two numbers, keeps the rest. -/
theorem zipNR_polyTime (f : ℕ × ℕ → ℕ) (hfe : ∀ c, (fe c).length ≤ 1)
    (hf : ∀ p : ℕ × ℕ, f p = if clr (st stp (Nat.bits p.1) (Nat.bits p.2)
      (max (Nat.bits p.1).length (Nat.bits p.2).length)) then 0
      else val (resN stp o fe (Nat.bits p.1) (Nat.bits p.2))) :
    PEqualNP.Library.ComputableInPolyTime
      (fun p : ℕ × ℕ × List Bool => encodeNat p.1 ++ encodeNat p.2.1 ++ p.2.2)
      (fun q : ℕ × List Bool => encodeNat q.1 ++ q.2) (fun p => (f (p.1, p.2.1), p.2.2)) := by
  refine computableInPolyTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ (progNR stp o fe clr) 0 1 none
    (Equiv.refl _) (Equiv.refl _) (Polynomial.C 10 * Polynomial.X + Polynomial.C 40) (fun p => ?_)
  obtain ⟨t, ht, hr⟩ := progNR_run stp o fe clr (Nat.bits p.1) (Nat.bits p.2.1) p.2.2 hfe
  refine ⟨t, ?_, ?_⟩
  · simp [encodeNat] at ht ⊢
    have h1 : (pairs (Nat.bits p.1)).length = 2 * (Nat.bits p.1).length := length_pairs _
    have h2 : (pairs (Nat.bits p.2.1)).length = 2 * (Nat.bits p.2.1).length := length_pairs _
    simp [pairs] at h1 h2
    omega
  · simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1]
    have hout : encodeNat (f (p.1, p.2.1)) = pairs (if clr (st stp (Nat.bits p.1) (Nat.bits p.2.1)
          (max (Nat.bits p.1).length (Nat.bits p.2.1).length)) then [] else
          norm (resN stp o fe (Nat.bits p.1) (Nat.bits p.2.1))) ++ [false] := by
      rw [hf]
      split_ifs
      · rfl
      · show pairs (Nat.bits _) ++ [false] = _
        rw [bits_val_norm]
    rw [hout]
    convert hr using 3
    · simp [encodeNat, pairs]
    · simp

open PEqualNP.CircuitLowerBounds in
/-- `zipNR_polyTime` with its step bound kept explicit. -/
theorem zipNR_time (f : ℕ × ℕ → ℕ) (hfe : ∀ c, (fe c).length ≤ 1)
    (hf : ∀ p : ℕ × ℕ, f p = if clr (st stp (Nat.bits p.1) (Nat.bits p.2)
      (max (Nat.bits p.1).length (Nat.bits p.2).length)) then 0
      else val (resN stp o fe (Nat.bits p.1) (Nat.bits p.2))) :
    PEqualNP.Library.ComputableInTime
      (fun p : ℕ × ℕ × List Bool => encodeNat p.1 ++ encodeNat p.2.1 ++ p.2.2)
      (fun q : ℕ × List Bool => encodeNat q.1 ++ q.2) (fun p => (f (p.1, p.2.1), p.2.2)) (fun n => 10 * n + 40) := by
  refine computableInTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ (progNR stp o fe clr) 0 1 none
    (Equiv.refl _) (Equiv.refl _) (fun n => 10 * n + 40) (fun p => ?_)
  obtain ⟨t, ht, hr⟩ := progNR_run stp o fe clr (Nat.bits p.1) (Nat.bits p.2.1) p.2.2 hfe
  refine ⟨t, ?_, ?_⟩
  · simp [encodeNat] at ht ⊢
    have h1 : (pairs (Nat.bits p.1)).length = 2 * (Nat.bits p.1).length := length_pairs _
    have h2 : (pairs (Nat.bits p.2.1)).length = 2 * (Nat.bits p.2.1).length := length_pairs _
    simp [pairs] at h1 h2
    omega
  · simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1]
    have hout : encodeNat (f (p.1, p.2.1)) = pairs (if clr (st stp (Nat.bits p.1) (Nat.bits p.2.1)
          (max (Nat.bits p.1).length (Nat.bits p.2.1).length)) then [] else
          norm (resN stp o fe (Nat.bits p.1) (Nat.bits p.2.1))) ++ [false] := by
      rw [hf]
      split_ifs
      · rfl
      · show pairs (Nat.bits _) ++ [false] = _
        rw [bits_val_norm]
    rw [hout]
    convert hr using 3
    · simp [encodeNat, pairs]
    · simp

/-! ### calculator operations -/

theorem st_add (A B : List Bool) : ∀ i, st (fun c x y => maj x y c) A B i = cs false A B i := by
  intro i; induction i with
  | zero => rfl
  | succ i ih => simp only [st, cs, ih]

open PEqualNP.CircuitLowerBounds in
theorem addR_polyTime : PEqualNP.Library.ComputableInPolyTime
    (fun p : ℕ × ℕ × List Bool => encodeNat p.1 ++ encodeNat p.2.1 ++ p.2.2)
    (fun q : ℕ × List Bool => encodeNat q.1 ++ q.2) (fun p => (p.1 + p.2.1, p.2.2)) := by
  refine zipNR_polyTime (fun c x y => maj x y c) (fun c x y => sbit x y c) cst (fun _ => false)
    (fun p => p.1 + p.2) (fun c => by cases c <;> simp [cst]) (fun p => ?_)
  simp only [Bool.false_eq_true, ite_false, resN, obits, st_add]
  have hadd := addc_prefix false (Nat.bits p.1) (Nat.bits p.2) _ le_rfl
  rw [List.drop_eq_nil_of_le (le_max_left _ _), List.drop_eq_nil_of_le (le_max_right _ _)] at hadd
  have hcst : ∀ c, addc c [] [] = cst c := fun c => by cases c <;> simp [addc, cst]
  rw [hcst] at hadd
  have : (List.map (fun j => sbit (hd0 (List.drop j (Nat.bits p.1))) (hd0 (List.drop j (Nat.bits p.2)))
      (cs false (Nat.bits p.1) (Nat.bits p.2) j)) (List.range (max (Nat.bits p.1).length (Nat.bits p.2).length))) =
      List.map (ob false (Nat.bits p.1) (Nat.bits p.2)) (List.range (max (Nat.bits p.1).length (Nat.bits p.2).length)) := rfl
  rw [this, ← hadd, TMC.MulMath.val_addc, val_bits, val_bits]
  simp

open PEqualNP.CircuitLowerBounds in
/-- `addR_polyTime` with its step bound kept explicit. -/
theorem addR_time : PEqualNP.Library.ComputableInTime
    (fun p : ℕ × ℕ × List Bool => encodeNat p.1 ++ encodeNat p.2.1 ++ p.2.2)
    (fun q : ℕ × List Bool => encodeNat q.1 ++ q.2) (fun p => (p.1 + p.2.1, p.2.2)) (fun n => 10 * n + 40) := by
  refine zipNR_time (fun c x y => maj x y c) (fun c x y => sbit x y c) cst (fun _ => false)
    (fun p => p.1 + p.2) (fun c => by cases c <;> simp [cst]) (fun p => ?_)
  simp only [Bool.false_eq_true, ite_false, resN, obits, st_add]
  have hadd := addc_prefix false (Nat.bits p.1) (Nat.bits p.2) _ le_rfl
  rw [List.drop_eq_nil_of_le (le_max_left _ _), List.drop_eq_nil_of_le (le_max_right _ _)] at hadd
  have hcst : ∀ c, addc c [] [] = cst c := fun c => by cases c <;> simp [addc, cst]
  rw [hcst] at hadd
  have : (List.map (fun j => sbit (hd0 (List.drop j (Nat.bits p.1))) (hd0 (List.drop j (Nat.bits p.2)))
      (cs false (Nat.bits p.1) (Nat.bits p.2) j)) (List.range (max (Nat.bits p.1).length (Nat.bits p.2).length))) =
      List.map (ob false (Nat.bits p.1) (Nat.bits p.2)) (List.range (max (Nat.bits p.1).length (Nat.bits p.2).length)) := rfl
  rw [this, ← hadd, TMC.MulMath.val_addc, val_bits, val_bits]
  simp

open PEqualNP.CircuitLowerBounds in
theorem subR_polyTime : PEqualNP.Library.ComputableInPolyTime
    (fun p : ℕ × ℕ × List Bool => encodeNat p.1 ++ encodeNat p.2.1 ++ p.2.2)
    (fun q : ℕ × List Bool => encodeNat q.1 ++ q.2) (fun p => (p.1 - p.2.1, p.2.2)) := by
  refine zipNR_polyTime TMC.Sub.bor TMC.Sub.dif (fun _ => []) id (fun p => p.1 - p.2) (by simp) (fun p => ?_)
  have hi := TMC.Sub.sub_inv (Nat.bits p.1) (Nat.bits p.2) (max (Nat.bits p.1).length (Nat.bits p.2).length)
  have hl := TMC.Sub.val_obits_lt TMC.Sub.bor TMC.Sub.dif (Nat.bits p.1) (Nat.bits p.2)
    (max (Nat.bits p.1).length (Nat.bits p.2).length)
  rw [val_take_len _ _ (le_max_left _ _), val_take_len _ _ (le_max_right _ _), val_bits, val_bits] at hi
  simp only [resN, List.append_nil, id]
  generalize val (obits TMC.Sub.bor TMC.Sub.dif (Nat.bits p.1) (Nat.bits p.2) _) = vo at *
  generalize 2 ^ _ = P at *
  cases h : st TMC.Sub.bor (Nat.bits p.1) (Nat.bits p.2) (max (Nat.bits p.1).length (Nat.bits p.2).length) <;>
    simp [h] at hi ⊢ <;> omega

open PEqualNP.CircuitLowerBounds in
/-- `subR_polyTime` with its step bound kept explicit. -/
theorem subR_time : PEqualNP.Library.ComputableInTime
    (fun p : ℕ × ℕ × List Bool => encodeNat p.1 ++ encodeNat p.2.1 ++ p.2.2)
    (fun q : ℕ × List Bool => encodeNat q.1 ++ q.2) (fun p => (p.1 - p.2.1, p.2.2)) (fun n => 10 * n + 40) := by
  refine zipNR_time TMC.Sub.bor TMC.Sub.dif (fun _ => []) id (fun p => p.1 - p.2) (by simp) (fun p => ?_)
  have hi := TMC.Sub.sub_inv (Nat.bits p.1) (Nat.bits p.2) (max (Nat.bits p.1).length (Nat.bits p.2).length)
  have hl := TMC.Sub.val_obits_lt TMC.Sub.bor TMC.Sub.dif (Nat.bits p.1) (Nat.bits p.2)
    (max (Nat.bits p.1).length (Nat.bits p.2).length)
  rw [val_take_len _ _ (le_max_left _ _), val_take_len _ _ (le_max_right _ _), val_bits, val_bits] at hi
  simp only [resN, List.append_nil, id]
  generalize val (obits TMC.Sub.bor TMC.Sub.dif (Nat.bits p.1) (Nat.bits p.2) _) = vo at *
  generalize 2 ^ _ = P at *
  cases h : st TMC.Sub.bor (Nat.bits p.1) (Nat.bits p.2) (max (Nat.bits p.1).length (Nat.bits p.2).length) <;>
    simp [h] at hi ⊢ <;> omega

end TMC.Calc

#print axioms TMC.Calc.addR_polyTime
#print axioms TMC.Calc.subR_polyTime
end


-- ==== PEqualNP.TMC.Stack
section

/-! Stack-manipulation operations for the calculator: `dup`, `swap`, `drop`, `push k`. -/

namespace TMC.Stack
open TMC Prog TMC.Add TMC.ZipNat PEqualNP.CircuitLowerBounds

theorem enc_split (a : ℕ) (r : List Bool) : encodeNat a ++ r = pairs (Nat.bits a) ++ false :: r := by
  simp [encodeNat, pairs]

/-- `(a, r) ↦ (a, a, r)` -/
def dupP : BP 6 :=
  .seq (.blk (TMC.B.pushC 2 false (TMC.B.pushC 3 false .done))) (.seq (movePairs 0 [2, 3])
    (.seq (moveTo 0 [4]) (.seq (moveTo 4 [1]) (.seq (.blk (TMC.B.pushC 1 false .done))
      (.seq (movePairs 2 [1]) (.seq (.blk (TMC.B.pushC 1 false .done)) (movePairs 3 [1])))))))

theorem dupP_run (A r : List Bool) :
    Run dupP (none, mk (pairs A ++ false :: r) [] [] [] [] [])
      (none, mk [] (pairs A ++ false :: (pairs A ++ false :: r)) [] [] [] [])
      (1 + ((2 * A.length + 3) + ((2 * r.length + 2) + ((2 * r.length + 2) + (1 + ((2 * A.length + 3) +
        (1 + (2 * A.length + 3)))))))) := by
  have h1 := Run.blk (TMC.B.pushC 2 false (TMC.B.pushC 3 false .done) : BB 6) (none, mk (pairs A ++ false :: r) [] [] [] [] [])
  have e1 : Blk.run (TMC.B.pushC 2 false (TMC.B.pushC 3 false .done) : BB 6) (none, mk (pairs A ++ false :: r) [] [] [] [] []) =
      (none, mk (pairs A ++ false :: r) [] [false] [false] [] []) := by
    simp only [TMC.B.pushC, Blk.run]; congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e1] at h1
  have h2 := movePairs_run (0 : Fin 6) [2, 3] (by simp) (by simp) A r none (mk (pairs A ++ false :: r) [] [false] [false] [] []) (by simp [mk])
  have e2 : (fun k => if k = (0 : Fin 6) then r else if k ∈ [(2 : Fin 6), 3] then pairs A.reverse ++ mk (pairs A ++ false :: r) [] [false] [false] [] [] k
      else mk (pairs A ++ false :: r) [] [false] [false] [] [] k) =
      mk r [] (pairs A.reverse ++ [false]) (pairs A.reverse ++ [false]) [] [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e2] at h2
  have h3 := moveTo_run (0 : Fin 6) [4] (by simp) (by simp) none (mk r [] (pairs A.reverse ++ [false]) (pairs A.reverse ++ [false]) [] [])
  have e3 : moveToS (0 : Fin 6) [4] (mk r [] (pairs A.reverse ++ [false]) (pairs A.reverse ++ [false]) [] []) =
      mk [] [] (pairs A.reverse ++ [false]) (pairs A.reverse ++ [false]) r.reverse [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e3] at h3
  have h4 := moveTo_run (4 : Fin 6) [1] (by simp) (by simp) none (mk [] [] (pairs A.reverse ++ [false]) (pairs A.reverse ++ [false]) r.reverse [])
  have e4 : moveToS (4 : Fin 6) [1] (mk [] [] (pairs A.reverse ++ [false]) (pairs A.reverse ++ [false]) r.reverse []) =
      mk [] r (pairs A.reverse ++ [false]) (pairs A.reverse ++ [false]) [] [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e4] at h4
  have h5 := Run.blk (TMC.B.pushC 1 false .done : BB 6) (none, mk [] r (pairs A.reverse ++ [false]) (pairs A.reverse ++ [false]) [] [])
  have e5 : Blk.run (TMC.B.pushC 1 false .done : BB 6) (none, mk [] r (pairs A.reverse ++ [false]) (pairs A.reverse ++ [false]) [] []) =
      (none, mk [] (false :: r) (pairs A.reverse ++ [false]) (pairs A.reverse ++ [false]) [] []) := by
    simp only [TMC.B.pushC, Blk.run]; congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e5] at h5
  have h6 := movePairs_run (2 : Fin 6) [1] (by simp) (by simp) A.reverse [] none
    (mk [] (false :: r) (pairs A.reverse ++ [false]) (pairs A.reverse ++ [false]) [] []) (by simp [mk])
  have e6 : (fun k => if k = (2 : Fin 6) then ([] : List Bool) else if k ∈ [(1 : Fin 6)] then
      pairs A.reverse.reverse ++ mk [] (false :: r) (pairs A.reverse ++ [false]) (pairs A.reverse ++ [false]) [] [] k
      else mk [] (false :: r) (pairs A.reverse ++ [false]) (pairs A.reverse ++ [false]) [] [] k) =
      mk [] (pairs A ++ false :: r) [] (pairs A.reverse ++ [false]) [] [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e6] at h6
  have h7 := Run.blk (TMC.B.pushC 1 false .done : BB 6) (none, mk [] (pairs A ++ false :: r) [] (pairs A.reverse ++ [false]) [] [])
  have e7 : Blk.run (TMC.B.pushC 1 false .done : BB 6) (none, mk [] (pairs A ++ false :: r) [] (pairs A.reverse ++ [false]) [] []) =
      (none, mk [] (false :: (pairs A ++ false :: r)) [] (pairs A.reverse ++ [false]) [] []) := by
    simp only [TMC.B.pushC, Blk.run]; congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e7] at h7
  have h8 := movePairs_run (3 : Fin 6) [1] (by simp) (by simp) A.reverse [] none
    (mk [] (false :: (pairs A ++ false :: r)) [] (pairs A.reverse ++ [false]) [] []) (by simp [mk])
  have e8 : (fun k => if k = (3 : Fin 6) then ([] : List Bool) else if k ∈ [(1 : Fin 6)] then
      pairs A.reverse.reverse ++ mk [] (false :: (pairs A ++ false :: r)) [] (pairs A.reverse ++ [false]) [] [] k
      else mk [] (false :: (pairs A ++ false :: r)) [] (pairs A.reverse ++ [false]) [] [] k) =
      mk [] (pairs A ++ false :: (pairs A ++ false :: r)) [] [] [] [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e8] at h8
  have h3' := h3; have h4' := h4
  simp only [mk, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one, Matrix.head_cons,
    List.length_reverse] at h3' h4'
  exact Run.seq h1 (Run.seq h2 (Run.retime (Run.seq h3 (Run.seq h4 (Run.seq h5 (Run.seq h6 (Run.seq h7 h8)))))
    (by simp [mk])))

theorem dupR_polyTime : PEqualNP.Library.ComputableInPolyTime
    (fun p : ℕ × List Bool => encodeNat p.1 ++ p.2)
    (fun q : ℕ × ℕ × List Bool => encodeNat q.1 ++ encodeNat q.2.1 ++ q.2.2) (fun p => (p.1, p.1, p.2)) := by
  refine computableInPolyTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ dupP 0 1 none
    (Equiv.refl _) (Equiv.refl _) (Polynomial.C 10 * Polynomial.X + Polynomial.C 20) (fun p => ?_)
  have hr := dupP_run (Nat.bits p.1) p.2
  simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1, List.append_assoc]
  rw [enc_split, enc_split]
  refine ⟨_, ?_, hr⟩
  simp [encodeNat]
  have h1 : (pairs (Nat.bits p.1)).length = 2 * (Nat.bits p.1).length := length_pairs _
  simp [pairs] at h1
  omega

/-- `dupR_polyTime` with its step bound kept explicit. -/
theorem dupR_time : PEqualNP.Library.ComputableInTime
    (fun p : ℕ × List Bool => encodeNat p.1 ++ p.2)
    (fun q : ℕ × ℕ × List Bool => encodeNat q.1 ++ encodeNat q.2.1 ++ q.2.2) (fun p => (p.1, p.1, p.2)) (fun n => 10 * n + 20) := by
  refine computableInTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ dupP 0 1 none
    (Equiv.refl _) (Equiv.refl _) (fun n => 10 * n + 20) (fun p => ?_)
  have hr := dupP_run (Nat.bits p.1) p.2
  simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1, List.append_assoc]
  rw [enc_split, enc_split]
  refine ⟨_, ?_, hr⟩
  simp [encodeNat]
  have h1 : (pairs (Nat.bits p.1)).length = 2 * (Nat.bits p.1).length := length_pairs _
  simp [pairs] at h1
  omega

/-- `(a, b, r) ↦ (b, a, r)` -/
def swapP : BP 6 :=
  .seq (.blk (TMC.B.pushC 2 false (TMC.B.pushC 3 false .done))) (.seq (movePairs 0 [2]) (.seq (movePairs 0 [3])
    (.seq (moveTo 0 [4]) (.seq (moveTo 4 [1]) (.seq (.blk (TMC.B.pushC 1 false .done))
      (.seq (movePairs 2 [1]) (.seq (.blk (TMC.B.pushC 1 false .done)) (movePairs 3 [1]))))))))

theorem swapP_run (A B r : List Bool) :
    ∃ t, t ≤ 4 * A.length + 4 * B.length + 4 * r.length + 20 ∧
    Run swapP (none, mk (pairs A ++ false :: (pairs B ++ false :: r)) [] [] [] [] [])
      (none, mk [] (pairs B ++ false :: (pairs A ++ false :: r)) [] [] [] []) t := by
  have h1 := Run.blk (TMC.B.pushC 2 false (TMC.B.pushC 3 false .done) : BB 6) (none, mk (pairs A ++ false :: (pairs B ++ false :: r)) [] [] [] [] [])
  have e1 : Blk.run (TMC.B.pushC 2 false (TMC.B.pushC 3 false .done) : BB 6) (none, mk (pairs A ++ false :: (pairs B ++ false :: r)) [] [] [] [] []) =
      (none, mk (pairs A ++ false :: (pairs B ++ false :: r)) [] [false] [false] [] []) := by
    simp only [TMC.B.pushC, Blk.run]; congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e1] at h1
  have h2 := movePairs_run (0 : Fin 6) [2] (by simp) (by simp) A (pairs B ++ false :: r) none
    (mk (pairs A ++ false :: (pairs B ++ false :: r)) [] [false] [false] [] []) (by simp [mk])
  have e2 : (fun k => if k = (0 : Fin 6) then pairs B ++ false :: r else if k ∈ [(2 : Fin 6)] then
      pairs A.reverse ++ mk (pairs A ++ false :: (pairs B ++ false :: r)) [] [false] [false] [] [] k
      else mk (pairs A ++ false :: (pairs B ++ false :: r)) [] [false] [false] [] [] k) =
      mk (pairs B ++ false :: r) [] (pairs A.reverse ++ [false]) [false] [] [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e2] at h2
  have h3 := movePairs_run (0 : Fin 6) [3] (by simp) (by simp) B r none
    (mk (pairs B ++ false :: r) [] (pairs A.reverse ++ [false]) [false] [] []) (by simp [mk])
  have e3 : (fun k => if k = (0 : Fin 6) then r else if k ∈ [(3 : Fin 6)] then
      pairs B.reverse ++ mk (pairs B ++ false :: r) [] (pairs A.reverse ++ [false]) [false] [] [] k
      else mk (pairs B ++ false :: r) [] (pairs A.reverse ++ [false]) [false] [] [] k) =
      mk r [] (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) [] [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e3] at h3
  have h4 := moveTo_run (0 : Fin 6) [4] (by simp) (by simp) none (mk r [] (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) [] [])
  have e4 : moveToS (0 : Fin 6) [4] (mk r [] (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) [] []) =
      mk [] [] (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) r.reverse [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e4] at h4
  have h5 := moveTo_run (4 : Fin 6) [1] (by simp) (by simp) none (mk [] [] (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) r.reverse [])
  have e5 : moveToS (4 : Fin 6) [1] (mk [] [] (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) r.reverse []) =
      mk [] r (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) [] [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e5] at h5
  have h6 := Run.blk (TMC.B.pushC 1 false .done : BB 6) (none, mk [] r (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) [] [])
  have e6 : Blk.run (TMC.B.pushC 1 false .done : BB 6) (none, mk [] r (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) [] []) =
      (none, mk [] (false :: r) (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) [] []) := by
    simp only [TMC.B.pushC, Blk.run]; congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e6] at h6
  have h7 := movePairs_run (2 : Fin 6) [1] (by simp) (by simp) A.reverse [] none
    (mk [] (false :: r) (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) [] []) (by simp [mk])
  have e7 : (fun k => if k = (2 : Fin 6) then ([] : List Bool) else if k ∈ [(1 : Fin 6)] then
      pairs A.reverse.reverse ++ mk [] (false :: r) (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) [] [] k
      else mk [] (false :: r) (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) [] [] k) =
      mk [] (pairs A ++ false :: r) [] (pairs B.reverse ++ [false]) [] [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e7] at h7
  have h8 := Run.blk (TMC.B.pushC 1 false .done : BB 6) (none, mk [] (pairs A ++ false :: r) [] (pairs B.reverse ++ [false]) [] [])
  have e8 : Blk.run (TMC.B.pushC 1 false .done : BB 6) (none, mk [] (pairs A ++ false :: r) [] (pairs B.reverse ++ [false]) [] []) =
      (none, mk [] (false :: (pairs A ++ false :: r)) [] (pairs B.reverse ++ [false]) [] []) := by
    simp only [TMC.B.pushC, Blk.run]; congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e8] at h8
  have h9 := movePairs_run (3 : Fin 6) [1] (by simp) (by simp) B.reverse [] none
    (mk [] (false :: (pairs A ++ false :: r)) [] (pairs B.reverse ++ [false]) [] []) (by simp [mk])
  have e9 : (fun k => if k = (3 : Fin 6) then ([] : List Bool) else if k ∈ [(1 : Fin 6)] then
      pairs B.reverse.reverse ++ mk [] (false :: (pairs A ++ false :: r)) [] (pairs B.reverse ++ [false]) [] [] k
      else mk [] (false :: (pairs A ++ false :: r)) [] (pairs B.reverse ++ [false]) [] [] k) =
      mk [] (pairs B ++ false :: (pairs A ++ false :: r)) [] [] [] [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e9] at h9
  refine ⟨_, ?_, Run.seq h1 (Run.seq h2 (Run.seq h3 (Run.seq h4 (Run.seq h5 (Run.seq h6 (Run.seq h7 (Run.seq h8 h9)))))))⟩
  simp [mk]
  omega

theorem swapR_polyTime : PEqualNP.Library.ComputableInPolyTime
    (fun p : ℕ × ℕ × List Bool => encodeNat p.1 ++ encodeNat p.2.1 ++ p.2.2)
    (fun q : ℕ × ℕ × List Bool => encodeNat q.1 ++ encodeNat q.2.1 ++ q.2.2) (fun p => (p.2.1, p.1, p.2.2)) := by
  refine computableInPolyTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ swapP 0 1 none
    (Equiv.refl _) (Equiv.refl _) (Polynomial.C 10 * Polynomial.X + Polynomial.C 30) (fun p => ?_)
  obtain ⟨t, ht, hr⟩ := swapP_run (Nat.bits p.1) (Nat.bits p.2.1) p.2.2
  simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1, List.append_assoc]
  rw [enc_split, enc_split, enc_split, enc_split]
  refine ⟨_, ?_, hr⟩
  simp [encodeNat]
  have h1 : (pairs (Nat.bits p.1)).length = 2 * (Nat.bits p.1).length := length_pairs _
  have h2 : (pairs (Nat.bits p.2.1)).length = 2 * (Nat.bits p.2.1).length := length_pairs _
  simp [pairs] at h1 h2
  omega

/-- `swapR_polyTime` with its step bound kept explicit. -/
theorem swapR_time : PEqualNP.Library.ComputableInTime
    (fun p : ℕ × ℕ × List Bool => encodeNat p.1 ++ encodeNat p.2.1 ++ p.2.2)
    (fun q : ℕ × ℕ × List Bool => encodeNat q.1 ++ encodeNat q.2.1 ++ q.2.2) (fun p => (p.2.1, p.1, p.2.2)) (fun n => 10 * n + 30) := by
  refine computableInTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ swapP 0 1 none
    (Equiv.refl _) (Equiv.refl _) (fun n => 10 * n + 30) (fun p => ?_)
  obtain ⟨t, ht, hr⟩ := swapP_run (Nat.bits p.1) (Nat.bits p.2.1) p.2.2
  simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1, List.append_assoc]
  rw [enc_split, enc_split, enc_split, enc_split]
  refine ⟨_, ?_, hr⟩
  simp [encodeNat]
  have h1 : (pairs (Nat.bits p.1)).length = 2 * (Nat.bits p.1).length := length_pairs _
  have h2 : (pairs (Nat.bits p.2.1)).length = 2 * (Nat.bits p.2.1).length := length_pairs _
  simp [pairs] at h1 h2
  omega

/-- `(a, r) ↦ r` -/
def dropP : BP 6 := .seq (movePairs 0 []) (.seq (moveTo 0 [2]) (moveTo 2 [1]))

theorem dropR_polyTime : PEqualNP.Library.ComputableInPolyTime
    (fun p : ℕ × List Bool => encodeNat p.1 ++ p.2) (fun r : List Bool => r) (fun p => p.2) := by
  refine computableInPolyTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ dropP 0 1 none
    (Equiv.refl _) (Equiv.refl _) (Polynomial.C 10 * Polynomial.X + Polynomial.C 20) (fun p => ?_)
  have h1 := movePairs_run (0 : Fin 6) [] (by simp) (by simp) (Nat.bits p.1) p.2 none
    (mk (pairs (Nat.bits p.1) ++ false :: p.2) [] [] [] [] []) (by simp [mk])
  have e1 : (fun k => if k = (0 : Fin 6) then p.2 else if k ∈ ([] : List (Fin 6)) then
      pairs (Nat.bits p.1).reverse ++ mk (pairs (Nat.bits p.1) ++ false :: p.2) [] [] [] [] [] k
      else mk (pairs (Nat.bits p.1) ++ false :: p.2) [] [] [] [] [] k) = mk p.2 [] [] [] [] [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e1] at h1
  have h2 := moveTo_run (0 : Fin 6) [2] (by simp) (by simp) none (mk p.2 [] [] [] [] [])
  have e2 : moveToS (0 : Fin 6) [2] (mk p.2 [] [] [] [] []) = mk [] [] p.2.reverse [] [] [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e2] at h2
  have h3 := moveTo_run (2 : Fin 6) [1] (by simp) (by simp) none (mk [] [] p.2.reverse [] [] [])
  have e3 : moveToS (2 : Fin 6) [1] (mk [] [] p.2.reverse [] [] []) = mk [] p.2 [] [] [] [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e3] at h3
  simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1]
  rw [enc_split]
  refine ⟨_, ?_, Run.seq h1 (Run.seq h2 h3)⟩
  simp [mk]
  have h1 : (pairs (Nat.bits p.1)).length = 2 * (Nat.bits p.1).length := length_pairs _
  simp [pairs] at h1 ⊢
  omega

/-- `dropR_polyTime` with its step bound kept explicit. -/
theorem dropR_time : PEqualNP.Library.ComputableInTime
    (fun p : ℕ × List Bool => encodeNat p.1 ++ p.2) (fun r : List Bool => r) (fun p => p.2) (fun n => 10 * n + 20) := by
  refine computableInTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ dropP 0 1 none
    (Equiv.refl _) (Equiv.refl _) (fun n => 10 * n + 20) (fun p => ?_)
  have h1 := movePairs_run (0 : Fin 6) [] (by simp) (by simp) (Nat.bits p.1) p.2 none
    (mk (pairs (Nat.bits p.1) ++ false :: p.2) [] [] [] [] []) (by simp [mk])
  have e1 : (fun k => if k = (0 : Fin 6) then p.2 else if k ∈ ([] : List (Fin 6)) then
      pairs (Nat.bits p.1).reverse ++ mk (pairs (Nat.bits p.1) ++ false :: p.2) [] [] [] [] [] k
      else mk (pairs (Nat.bits p.1) ++ false :: p.2) [] [] [] [] [] k) = mk p.2 [] [] [] [] [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e1] at h1
  have h2 := moveTo_run (0 : Fin 6) [2] (by simp) (by simp) none (mk p.2 [] [] [] [] [])
  have e2 : moveToS (0 : Fin 6) [2] (mk p.2 [] [] [] [] []) = mk [] [] p.2.reverse [] [] [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e2] at h2
  have h3 := moveTo_run (2 : Fin 6) [1] (by simp) (by simp) none (mk [] [] p.2.reverse [] [] [])
  have e3 : moveToS (2 : Fin 6) [1] (mk [] [] p.2.reverse [] [] []) = mk [] p.2 [] [] [] [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e3] at h3
  simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1]
  rw [enc_split]
  refine ⟨_, ?_, Run.seq h1 (Run.seq h2 h3)⟩
  simp [mk]
  have h1 : (pairs (Nat.bits p.1)).length = 2 * (Nat.bits p.1).length := length_pairs _
  simp [pairs] at h1 ⊢
  omega

/-- `r ↦ (k, r)` -/
def pushP (k : ℕ) : BP 6 := .seq (moveTo 0 [2]) (.seq (moveTo 2 [1]) (.blk (pushL 1 (encodeNat k).reverse .done)))

theorem pushR_polyTime (k : ℕ) : PEqualNP.Library.ComputableInPolyTime
    (fun r : List Bool => r) (fun q : ℕ × List Bool => encodeNat q.1 ++ q.2) (fun r => (k, r)) := by
  refine computableInPolyTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ (pushP k) 0 1 none
    (Equiv.refl _) (Equiv.refl _) (Polynomial.C 10 * Polynomial.X + Polynomial.C 10) (fun r => ?_)
  have h1 := moveTo_run (0 : Fin 6) [2] (by simp) (by simp) none (mk r [] [] [] [] [])
  have e1 : moveToS (0 : Fin 6) [2] (mk r [] [] [] [] []) = mk [] [] r.reverse [] [] [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e1] at h1
  have h2 := moveTo_run (2 : Fin 6) [1] (by simp) (by simp) none (mk [] [] r.reverse [] [] [])
  have e2 : moveToS (2 : Fin 6) [1] (mk [] [] r.reverse [] [] []) = mk [] r [] [] [] [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e2] at h2
  have h3 := Run.blk (pushL 1 (encodeNat k).reverse .done) (none, mk [] r [] [] [] [])
  rw [run_pushL] at h3
  have e3 : Blk.run (Blk.done : BB 6) ((none : Option Bool), Function.update (mk [] r [] [] [] []) 1 ((encodeNat k).reverse.reverse ++ mk [] r [] [] [] [] 1)) =
      (none, mk [] (encodeNat k ++ r) [] [] [] []) := by
    simp only [Blk.run]; congr 1; funext j; fin_cases j <;> simp [mk, Function.update_apply]
  rw [e3] at h3
  simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1]
  refine ⟨_, ?_, Run.seq h1 (Run.seq h2 h3)⟩
  simp [mk]
  omega

/-- `pushR_polyTime` with its step bound kept explicit. -/
theorem pushR_time (k : ℕ) : PEqualNP.Library.ComputableInTime
    (fun r : List Bool => r) (fun q : ℕ × List Bool => encodeNat q.1 ++ q.2) (fun r => (k, r)) (fun n => 10 * n + 10) := by
  refine computableInTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ (pushP k) 0 1 none
    (Equiv.refl _) (Equiv.refl _) (fun n => 10 * n + 10) (fun r => ?_)
  have h1 := moveTo_run (0 : Fin 6) [2] (by simp) (by simp) none (mk r [] [] [] [] [])
  have e1 : moveToS (0 : Fin 6) [2] (mk r [] [] [] [] []) = mk [] [] r.reverse [] [] [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e1] at h1
  have h2 := moveTo_run (2 : Fin 6) [1] (by simp) (by simp) none (mk [] [] r.reverse [] [] [])
  have e2 : moveToS (2 : Fin 6) [1] (mk [] [] r.reverse [] [] []) = mk [] r [] [] [] [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e2] at h2
  have h3 := Run.blk (pushL 1 (encodeNat k).reverse .done) (none, mk [] r [] [] [] [])
  rw [run_pushL] at h3
  have e3 : Blk.run (Blk.done : BB 6) ((none : Option Bool), Function.update (mk [] r [] [] [] []) 1 ((encodeNat k).reverse.reverse ++ mk [] r [] [] [] [] 1)) =
      (none, mk [] (encodeNat k ++ r) [] [] [] []) := by
    simp only [Blk.run]; congr 1; funext j; fin_cases j <;> simp [mk, Function.update_apply]
  rw [e3] at h3
  simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1]
  refine ⟨_, ?_, Run.seq h1 (Run.seq h2 h3)⟩
  simp [mk]
  omega

def rotP : BP 6 :=
  (.seq (.blk (TMC.B.pushC 2 false (TMC.B.pushC 3 false (TMC.B.pushC 4 false .done)) : BB 6)) (.seq (movePairs 0 [2]) (.seq (movePairs 0 [3]) (.seq (movePairs 0 [4]) (.seq (moveTo 0 [5]) (.seq (moveTo 5 [1]) (.seq (.blk (TMC.B.pushC 1 false .done : BB 6)) (.seq (movePairs 2 [1]) (.seq (.blk (TMC.B.pushC 1 false .done : BB 6)) (.seq (movePairs 4 [1]) (.seq (.blk (TMC.B.pushC 1 false .done : BB 6)) (movePairs 3 [1]))))))))))))

theorem rotP_run (A B C r : List Bool) :
    ∃ t, t ≤ 4 * A.length + 4 * B.length + 4 * C.length + 4 * r.length + 30 ∧
    Run rotP (none, mk (pairs A ++ (false :: (pairs B ++ (false :: (pairs C ++ (false :: r)))))) [] [] [] [] [])
      (none, mk [] (pairs B ++ (false :: (pairs C ++ (false :: (pairs A ++ (false :: r)))))) [] [] [] []) t := by
  have h1 := Run.blk (TMC.B.pushC 2 false (TMC.B.pushC 3 false (TMC.B.pushC 4 false .done)) : BB 6) (none, mk (pairs A ++ (false :: (pairs B ++ (false :: (pairs C ++ (false :: r)))))) [] [] [] [] [])
  have e1 : Blk.run (TMC.B.pushC 2 false (TMC.B.pushC 3 false (TMC.B.pushC 4 false .done)) : BB 6) (none, mk (pairs A ++ (false :: (pairs B ++ (false :: (pairs C ++ (false :: r)))))) [] [] [] [] []) = (none, mk (pairs A ++ (false :: (pairs B ++ (false :: (pairs C ++ (false :: r)))))) [] [false] [false] [false] []) := by
    simp only [TMC.B.pushC, Blk.run]; congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e1] at h1
  have h2 := movePairs_run (0 : Fin 6) [2] (by simp) (by simp) A (pairs B ++ (false :: (pairs C ++ (false :: r)))) none (mk (pairs A ++ (false :: (pairs B ++ (false :: (pairs C ++ (false :: r)))))) [] [false] [false] [false] []) (by simp [mk])
  have e2 : (fun k => if k = (0 : Fin 6) then (pairs B ++ (false :: (pairs C ++ (false :: r)))) else if k ∈ [(2 : Fin 6)] then pairs A.reverse ++ (mk (pairs A ++ (false :: (pairs B ++ (false :: (pairs C ++ (false :: r)))))) [] [false] [false] [false] []) k else (mk (pairs A ++ (false :: (pairs B ++ (false :: (pairs C ++ (false :: r)))))) [] [false] [false] [false] []) k) = mk (pairs B ++ (false :: (pairs C ++ (false :: r)))) [] (pairs A.reverse ++ [false]) [false] [false] [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e2] at h2
  have h3 := movePairs_run (0 : Fin 6) [3] (by simp) (by simp) B (pairs C ++ (false :: r)) none (mk (pairs B ++ (false :: (pairs C ++ (false :: r)))) [] (pairs A.reverse ++ [false]) [false] [false] []) (by simp [mk])
  have e3 : (fun k => if k = (0 : Fin 6) then (pairs C ++ (false :: r)) else if k ∈ [(3 : Fin 6)] then pairs B.reverse ++ (mk (pairs B ++ (false :: (pairs C ++ (false :: r)))) [] (pairs A.reverse ++ [false]) [false] [false] []) k else (mk (pairs B ++ (false :: (pairs C ++ (false :: r)))) [] (pairs A.reverse ++ [false]) [false] [false] []) k) = mk (pairs C ++ (false :: r)) [] (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) [false] [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e3] at h3
  have h4 := movePairs_run (0 : Fin 6) [4] (by simp) (by simp) C r none (mk (pairs C ++ (false :: r)) [] (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) [false] []) (by simp [mk])
  have e4 : (fun k => if k = (0 : Fin 6) then r else if k ∈ [(4 : Fin 6)] then pairs C.reverse ++ (mk (pairs C ++ (false :: r)) [] (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) [false] []) k else (mk (pairs C ++ (false :: r)) [] (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) [false] []) k) = mk r [] (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) (pairs C.reverse ++ [false]) [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e4] at h4
  have h5 := moveTo_run (0 : Fin 6) [5] (by simp) (by simp) none (mk r [] (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) (pairs C.reverse ++ [false]) [])
  have e5 : moveToS (0 : Fin 6) [5] (mk r [] (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) (pairs C.reverse ++ [false]) []) = mk [] [] (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) (pairs C.reverse ++ [false]) r.reverse := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e5] at h5
  have h6 := moveTo_run (5 : Fin 6) [1] (by simp) (by simp) none (mk [] [] (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) (pairs C.reverse ++ [false]) r.reverse)
  have e6 : moveToS (5 : Fin 6) [1] (mk [] [] (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) (pairs C.reverse ++ [false]) r.reverse) = mk [] r (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) (pairs C.reverse ++ [false]) [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e6] at h6
  have h7 := Run.blk (TMC.B.pushC 1 false .done : BB 6) (none, mk [] r (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) (pairs C.reverse ++ [false]) [])
  have e7 : Blk.run (TMC.B.pushC 1 false .done : BB 6) (none, mk [] r (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) (pairs C.reverse ++ [false]) []) = (none, mk [] (false :: r) (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) (pairs C.reverse ++ [false]) []) := by
    simp only [TMC.B.pushC, Blk.run]; congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e7] at h7
  have h8 := movePairs_run (2 : Fin 6) [1] (by simp) (by simp) A.reverse [] none (mk [] (false :: r) (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) (pairs C.reverse ++ [false]) []) (by simp [mk])
  have e8 : (fun k => if k = (2 : Fin 6) then [] else if k ∈ [(1 : Fin 6)] then pairs A.reverse.reverse ++ (mk [] (false :: r) (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) (pairs C.reverse ++ [false]) []) k else (mk [] (false :: r) (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) (pairs C.reverse ++ [false]) []) k) = mk [] (pairs A ++ (false :: r)) [] (pairs B.reverse ++ [false]) (pairs C.reverse ++ [false]) [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e8] at h8
  have h9 := Run.blk (TMC.B.pushC 1 false .done : BB 6) (none, mk [] (pairs A ++ (false :: r)) [] (pairs B.reverse ++ [false]) (pairs C.reverse ++ [false]) [])
  have e9 : Blk.run (TMC.B.pushC 1 false .done : BB 6) (none, mk [] (pairs A ++ (false :: r)) [] (pairs B.reverse ++ [false]) (pairs C.reverse ++ [false]) []) = (none, mk [] (false :: (pairs A ++ (false :: r))) [] (pairs B.reverse ++ [false]) (pairs C.reverse ++ [false]) []) := by
    simp only [TMC.B.pushC, Blk.run]; congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e9] at h9
  have h10 := movePairs_run (4 : Fin 6) [1] (by simp) (by simp) C.reverse [] none (mk [] (false :: (pairs A ++ (false :: r))) [] (pairs B.reverse ++ [false]) (pairs C.reverse ++ [false]) []) (by simp [mk])
  have e10 : (fun k => if k = (4 : Fin 6) then [] else if k ∈ [(1 : Fin 6)] then pairs C.reverse.reverse ++ (mk [] (false :: (pairs A ++ (false :: r))) [] (pairs B.reverse ++ [false]) (pairs C.reverse ++ [false]) []) k else (mk [] (false :: (pairs A ++ (false :: r))) [] (pairs B.reverse ++ [false]) (pairs C.reverse ++ [false]) []) k) = mk [] (pairs C ++ (false :: (pairs A ++ (false :: r)))) [] (pairs B.reverse ++ [false]) [] [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e10] at h10
  have h11 := Run.blk (TMC.B.pushC 1 false .done : BB 6) (none, mk [] (pairs C ++ (false :: (pairs A ++ (false :: r)))) [] (pairs B.reverse ++ [false]) [] [])
  have e11 : Blk.run (TMC.B.pushC 1 false .done : BB 6) (none, mk [] (pairs C ++ (false :: (pairs A ++ (false :: r)))) [] (pairs B.reverse ++ [false]) [] []) = (none, mk [] (false :: (pairs C ++ (false :: (pairs A ++ (false :: r))))) [] (pairs B.reverse ++ [false]) [] []) := by
    simp only [TMC.B.pushC, Blk.run]; congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e11] at h11
  have h12 := movePairs_run (3 : Fin 6) [1] (by simp) (by simp) B.reverse [] none (mk [] (false :: (pairs C ++ (false :: (pairs A ++ (false :: r))))) [] (pairs B.reverse ++ [false]) [] []) (by simp [mk])
  have e12 : (fun k => if k = (3 : Fin 6) then [] else if k ∈ [(1 : Fin 6)] then pairs B.reverse.reverse ++ (mk [] (false :: (pairs C ++ (false :: (pairs A ++ (false :: r))))) [] (pairs B.reverse ++ [false]) [] []) k else (mk [] (false :: (pairs C ++ (false :: (pairs A ++ (false :: r))))) [] (pairs B.reverse ++ [false]) [] []) k) = mk [] (pairs B ++ (false :: (pairs C ++ (false :: (pairs A ++ (false :: r)))))) [] [] [] [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e12] at h12
  refine ⟨_, ?_, (Run.seq h1 (Run.seq h2 (Run.seq h3 (Run.seq h4 (Run.seq h5 (Run.seq h6 (Run.seq h7 (Run.seq h8 (Run.seq h9 (Run.seq h10 (Run.seq h11 h12)))))))))))⟩
  simp [mk]
  omega


/-- `(a, b, c, r) ↦ (b, c, a, r)` -/
theorem rotR_polyTime : PEqualNP.Library.ComputableInPolyTime
    (fun p : ℕ × ℕ × ℕ × List Bool => encodeNat p.1 ++ encodeNat p.2.1 ++ encodeNat p.2.2.1 ++ p.2.2.2)
    (fun q : ℕ × ℕ × ℕ × List Bool => encodeNat q.1 ++ encodeNat q.2.1 ++ encodeNat q.2.2.1 ++ q.2.2.2)
    (fun p => (p.2.1, p.2.2.1, p.1, p.2.2.2)) := by
  refine computableInPolyTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ rotP 0 1 none
    (Equiv.refl _) (Equiv.refl _) (Polynomial.C 10 * Polynomial.X + Polynomial.C 40) (fun p => ?_)
  obtain ⟨t, ht, hr⟩ := rotP_run (Nat.bits p.1) (Nat.bits p.2.1) (Nat.bits p.2.2.1) p.2.2.2
  simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1, List.append_assoc]
  rw [enc_split, enc_split, enc_split, enc_split, enc_split, enc_split]
  refine ⟨_, ?_, hr⟩
  simp [encodeNat]
  have h1 : (pairs (Nat.bits p.1)).length = 2 * (Nat.bits p.1).length := length_pairs _
  have h2 : (pairs (Nat.bits p.2.1)).length = 2 * (Nat.bits p.2.1).length := length_pairs _
  have h3 : (pairs (Nat.bits p.2.2.1)).length = 2 * (Nat.bits p.2.2.1).length := length_pairs _
  simp [pairs] at h1 h2 h3
  omega

/-- `rotR_polyTime` with its step bound kept explicit. -/
theorem rotR_time : PEqualNP.Library.ComputableInTime
    (fun p : ℕ × ℕ × ℕ × List Bool => encodeNat p.1 ++ encodeNat p.2.1 ++ encodeNat p.2.2.1 ++ p.2.2.2)
    (fun q : ℕ × ℕ × ℕ × List Bool => encodeNat q.1 ++ encodeNat q.2.1 ++ encodeNat q.2.2.1 ++ q.2.2.2)
    (fun p => (p.2.1, p.2.2.1, p.1, p.2.2.2)) (fun n => 10 * n + 40) := by
  refine computableInTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ rotP 0 1 none
    (Equiv.refl _) (Equiv.refl _) (fun n => 10 * n + 40) (fun p => ?_)
  obtain ⟨t, ht, hr⟩ := rotP_run (Nat.bits p.1) (Nat.bits p.2.1) (Nat.bits p.2.2.1) p.2.2.2
  simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1, List.append_assoc]
  rw [enc_split, enc_split, enc_split, enc_split, enc_split, enc_split]
  refine ⟨_, ?_, hr⟩
  simp [encodeNat]
  have h1 : (pairs (Nat.bits p.1)).length = 2 * (Nat.bits p.1).length := length_pairs _
  have h2 : (pairs (Nat.bits p.2.1)).length = 2 * (Nat.bits p.2.1).length := length_pairs _
  have h3 : (pairs (Nat.bits p.2.2.1)).length = 2 * (Nat.bits p.2.2.1).length := length_pairs _
  simp [pairs] at h1 h2 h3
  omega

def overP : BP 6 :=
  (.seq (.blk (TMC.B.pushC 2 false .done : BB 6)) (.seq (movePairs 0 [2]) (.seq (.blk (TMC.B.pushC 3 false (TMC.B.pushC 4 false .done) : BB 6)) (.seq (movePairs 0 [3, 4]) (.seq (moveTo 0 [5]) (.seq (moveTo 5 [1]) (.seq (.blk (TMC.B.pushC 1 false .done : BB 6)) (.seq (movePairs 4 [1]) (.seq (.blk (TMC.B.pushC 1 false .done : BB 6)) (.seq (movePairs 2 [1]) (.seq (.blk (TMC.B.pushC 1 false .done : BB 6)) (movePairs 3 [1]))))))))))))

theorem overP_run (A B r : List Bool) :
    ∃ t, t ≤ 4 * A.length + 6 * B.length + 4 * r.length + 30 ∧
    Run overP (none, mk (pairs A ++ (false :: (pairs B ++ (false :: r)))) [] [] [] [] [])
      (none, mk [] (pairs B ++ (false :: (pairs A ++ (false :: (pairs B ++ (false :: r)))))) [] [] [] []) t := by
  have h1 := Run.blk (TMC.B.pushC 2 false .done : BB 6) (none, mk (pairs A ++ (false :: (pairs B ++ (false :: r)))) [] [] [] [] [])
  have e1 : Blk.run (TMC.B.pushC 2 false .done : BB 6) (none, mk (pairs A ++ (false :: (pairs B ++ (false :: r)))) [] [] [] [] []) = (none, mk (pairs A ++ (false :: (pairs B ++ (false :: r)))) [] [false] [] [] []) := by
    simp only [TMC.B.pushC, Blk.run]; congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e1] at h1
  have h2 := movePairs_run (0 : Fin 6) [2] (by simp) (by simp) A (pairs B ++ (false :: r)) none (mk (pairs A ++ (false :: (pairs B ++ (false :: r)))) [] [false] [] [] []) (by simp [mk])
  have e2 : (fun k => if k = (0 : Fin 6) then (pairs B ++ (false :: r)) else if k ∈ [(2 : Fin 6)] then pairs A.reverse ++ (mk (pairs A ++ (false :: (pairs B ++ (false :: r)))) [] [false] [] [] []) k else (mk (pairs A ++ (false :: (pairs B ++ (false :: r)))) [] [false] [] [] []) k) = mk (pairs B ++ (false :: r)) [] (pairs A.reverse ++ [false]) [] [] [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e2] at h2
  have h3 := Run.blk (TMC.B.pushC 3 false (TMC.B.pushC 4 false .done) : BB 6) (none, mk (pairs B ++ (false :: r)) [] (pairs A.reverse ++ [false]) [] [] [])
  have e3 : Blk.run (TMC.B.pushC 3 false (TMC.B.pushC 4 false .done) : BB 6) (none, mk (pairs B ++ (false :: r)) [] (pairs A.reverse ++ [false]) [] [] []) = (none, mk (pairs B ++ (false :: r)) [] (pairs A.reverse ++ [false]) [false] [false] []) := by
    simp only [TMC.B.pushC, Blk.run]; congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e3] at h3
  have h4 := movePairs_run (0 : Fin 6) [3, 4] (by simp) (by simp) B r none (mk (pairs B ++ (false :: r)) [] (pairs A.reverse ++ [false]) [false] [false] []) (by simp [mk])
  have e4 : (fun k => if k = (0 : Fin 6) then r else if k ∈ [(3 : Fin 6), (4 : Fin 6)] then pairs B.reverse ++ (mk (pairs B ++ (false :: r)) [] (pairs A.reverse ++ [false]) [false] [false] []) k else (mk (pairs B ++ (false :: r)) [] (pairs A.reverse ++ [false]) [false] [false] []) k) = mk r [] (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) (pairs B.reverse ++ [false]) [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e4] at h4
  have h5 := moveTo_run (0 : Fin 6) [5] (by simp) (by simp) none (mk r [] (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) (pairs B.reverse ++ [false]) [])
  have e5 : moveToS (0 : Fin 6) [5] (mk r [] (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) (pairs B.reverse ++ [false]) []) = mk [] [] (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) (pairs B.reverse ++ [false]) r.reverse := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e5] at h5
  have h6 := moveTo_run (5 : Fin 6) [1] (by simp) (by simp) none (mk [] [] (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) (pairs B.reverse ++ [false]) r.reverse)
  have e6 : moveToS (5 : Fin 6) [1] (mk [] [] (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) (pairs B.reverse ++ [false]) r.reverse) = mk [] r (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) (pairs B.reverse ++ [false]) [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e6] at h6
  have h7 := Run.blk (TMC.B.pushC 1 false .done : BB 6) (none, mk [] r (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) (pairs B.reverse ++ [false]) [])
  have e7 : Blk.run (TMC.B.pushC 1 false .done : BB 6) (none, mk [] r (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) (pairs B.reverse ++ [false]) []) = (none, mk [] (false :: r) (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) (pairs B.reverse ++ [false]) []) := by
    simp only [TMC.B.pushC, Blk.run]; congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e7] at h7
  have h8 := movePairs_run (4 : Fin 6) [1] (by simp) (by simp) B.reverse [] none (mk [] (false :: r) (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) (pairs B.reverse ++ [false]) []) (by simp [mk])
  have e8 : (fun k => if k = (4 : Fin 6) then [] else if k ∈ [(1 : Fin 6)] then pairs B.reverse.reverse ++ (mk [] (false :: r) (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) (pairs B.reverse ++ [false]) []) k else (mk [] (false :: r) (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) (pairs B.reverse ++ [false]) []) k) = mk [] (pairs B ++ (false :: r)) (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) [] [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e8] at h8
  have h9 := Run.blk (TMC.B.pushC 1 false .done : BB 6) (none, mk [] (pairs B ++ (false :: r)) (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) [] [])
  have e9 : Blk.run (TMC.B.pushC 1 false .done : BB 6) (none, mk [] (pairs B ++ (false :: r)) (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) [] []) = (none, mk [] (false :: (pairs B ++ (false :: r))) (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) [] []) := by
    simp only [TMC.B.pushC, Blk.run]; congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e9] at h9
  have h10 := movePairs_run (2 : Fin 6) [1] (by simp) (by simp) A.reverse [] none (mk [] (false :: (pairs B ++ (false :: r))) (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) [] []) (by simp [mk])
  have e10 : (fun k => if k = (2 : Fin 6) then [] else if k ∈ [(1 : Fin 6)] then pairs A.reverse.reverse ++ (mk [] (false :: (pairs B ++ (false :: r))) (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) [] []) k else (mk [] (false :: (pairs B ++ (false :: r))) (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) [] []) k) = mk [] (pairs A ++ (false :: (pairs B ++ (false :: r)))) [] (pairs B.reverse ++ [false]) [] [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e10] at h10
  have h11 := Run.blk (TMC.B.pushC 1 false .done : BB 6) (none, mk [] (pairs A ++ (false :: (pairs B ++ (false :: r)))) [] (pairs B.reverse ++ [false]) [] [])
  have e11 : Blk.run (TMC.B.pushC 1 false .done : BB 6) (none, mk [] (pairs A ++ (false :: (pairs B ++ (false :: r)))) [] (pairs B.reverse ++ [false]) [] []) = (none, mk [] (false :: (pairs A ++ (false :: (pairs B ++ (false :: r))))) [] (pairs B.reverse ++ [false]) [] []) := by
    simp only [TMC.B.pushC, Blk.run]; congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e11] at h11
  have h12 := movePairs_run (3 : Fin 6) [1] (by simp) (by simp) B.reverse [] none (mk [] (false :: (pairs A ++ (false :: (pairs B ++ (false :: r))))) [] (pairs B.reverse ++ [false]) [] []) (by simp [mk])
  have e12 : (fun k => if k = (3 : Fin 6) then [] else if k ∈ [(1 : Fin 6)] then pairs B.reverse.reverse ++ (mk [] (false :: (pairs A ++ (false :: (pairs B ++ (false :: r))))) [] (pairs B.reverse ++ [false]) [] []) k else (mk [] (false :: (pairs A ++ (false :: (pairs B ++ (false :: r))))) [] (pairs B.reverse ++ [false]) [] []) k) = mk [] (pairs B ++ (false :: (pairs A ++ (false :: (pairs B ++ (false :: r)))))) [] [] [] [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e12] at h12
  refine ⟨_, ?_, (Run.seq h1 (Run.seq h2 (Run.seq h3 (Run.seq h4 (Run.seq h5 (Run.seq h6 (Run.seq h7 (Run.seq h8 (Run.seq h9 (Run.seq h10 (Run.seq h11 h12)))))))))))⟩
  simp [mk]
  omega


/-- `(a, b, r) ↦ (b, a, b, r)` -/
theorem overR_polyTime : PEqualNP.Library.ComputableInPolyTime
    (fun p : ℕ × ℕ × List Bool => encodeNat p.1 ++ encodeNat p.2.1 ++ p.2.2)
    (fun q : ℕ × ℕ × ℕ × List Bool => encodeNat q.1 ++ encodeNat q.2.1 ++ encodeNat q.2.2.1 ++ q.2.2.2)
    (fun p => (p.2.1, p.1, p.2.1, p.2.2)) := by
  refine computableInPolyTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ overP 0 1 none
    (Equiv.refl _) (Equiv.refl _) (Polynomial.C 10 * Polynomial.X + Polynomial.C 40) (fun p => ?_)
  obtain ⟨t, ht, hr⟩ := overP_run (Nat.bits p.1) (Nat.bits p.2.1) p.2.2
  simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1, List.append_assoc]
  simp only [enc_split]
  refine ⟨_, ?_, hr⟩
  simp [encodeNat]
  have h1 : (pairs (Nat.bits p.1)).length = 2 * (Nat.bits p.1).length := length_pairs _
  have h2 : (pairs (Nat.bits p.2.1)).length = 2 * (Nat.bits p.2.1).length := length_pairs _
  simp [pairs] at h1 h2
  omega

/-- `overR_polyTime` with its step bound kept explicit. -/
theorem overR_time : PEqualNP.Library.ComputableInTime
    (fun p : ℕ × ℕ × List Bool => encodeNat p.1 ++ encodeNat p.2.1 ++ p.2.2)
    (fun q : ℕ × ℕ × ℕ × List Bool => encodeNat q.1 ++ encodeNat q.2.1 ++ encodeNat q.2.2.1 ++ q.2.2.2)
    (fun p => (p.2.1, p.1, p.2.1, p.2.2)) (fun n => 10 * n + 40) := by
  refine computableInTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ overP 0 1 none
    (Equiv.refl _) (Equiv.refl _) (fun n => 10 * n + 40) (fun p => ?_)
  obtain ⟨t, ht, hr⟩ := overP_run (Nat.bits p.1) (Nat.bits p.2.1) p.2.2
  simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1, List.append_assoc]
  simp only [enc_split]
  refine ⟨_, ?_, hr⟩
  simp [encodeNat]
  have h1 : (pairs (Nat.bits p.1)).length = 2 * (Nat.bits p.1).length := length_pairs _
  have h2 : (pairs (Nat.bits p.2.1)).length = 2 * (Nat.bits p.2.1).length := length_pairs _
  simp [pairs] at h1 h2
  omega

end TMC.Stack

#print axioms TMC.Stack.dupR_polyTime
#print axioms TMC.Stack.swapR_polyTime
#print axioms TMC.Stack.dropR_polyTime
#print axioms TMC.Stack.pushR_polyTime
#print axioms TMC.Stack.rotR_polyTime
#print axioms TMC.Stack.overR_polyTime
end


-- ==== PEqualNP.Library.Machines.Run
section

/-!
# Running machines: generic facts

Helper module (proofs only, no statement may use it).

* iterating the step function from `none` stays at `none`;
* a step-by-step simulation carries a run of one machine to a run of another;
* a stack grows by at most a constant per step (`maxPush`), so the output of a machine is at
  most the input length plus a constant times the number of steps;
* the initial and the final configuration written with `Function.update`;
* a polynomial with natural coefficients is monotone.
-/

namespace PEqualNP.Library.Machines

open Turing

theorem iterate_none {σ : Type} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

/-- If every step of `f` is matched by a step of `g` through `emb`, a run of `f` is matched by a
run of `g` of the same length. -/
theorem simulate {σ τ : Type} (f : σ → Option σ) (g : τ → Option τ) (emb : σ → τ)
    (h : ∀ c c', f c = some c' → g (emb c) = some (emb c')) :
    ∀ (n : ℕ) (a b : σ), (flip bind f)^[n] (some a) = some b →
      (flip bind g)^[n] (some (emb a)) = some (emb b) := by
  intro n
  induction n with
  | zero =>
    intro a b hab
    have : a = b := Option.some.inj hab
    rw [this]; rfl
  | succ n ih =>
    intro a b hab
    rw [Function.iterate_succ_apply] at hab ⊢
    cases hfa : f a with
    | none =>
      have e : flip bind f (some a) = none := hfa
      rw [e, iterate_none] at hab
      exact absurd hab (by simp)
    | some c =>
      have e : flip bind f (some a) = some c := hfa
      have e' : flip bind g (some (emb a)) = some (emb c) := h a c hfa
      rw [e] at hab
      rw [e']
      exact ih c b hab

section pushes

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

/-- The largest number of pushes one run of a statement can make. -/
def pushes : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushes q + 1
  | .peek _ _ q => pushes q
  | .pop _ _ q => pushes q
  | .load _ q => pushes q
  | .branch _ q₁ q₂ => max (pushes q₁) (pushes q₂)
  | .goto _ => 0
  | .halt => 0

theorem stepAux_length (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + pushes q := by
  induction q generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, pushes]
    refine (ih _ _).trans ?_
    by_cases h : k = k'
    · subst h
      rw [Function.update_self, List.length_cons]; omega
    · rw [Function.update_of_ne h]; omega
  | peek k' f q ih => exact ih _ _
  | pop k' f q ih =>
    simp only [TM2.stepAux, pushes]
    refine (ih _ _).trans ?_
    by_cases h : k = k'
    · subst h
      rw [Function.update_self, List.length_tail]; omega
    · rw [Function.update_of_ne h]
  | load a q ih => exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, pushes]
    cases f v
    · exact (ih₂ v S).trans (by have := le_max_right (pushes q₁) (pushes q₂); omega)
    · exact (ih₁ v S).trans (by have := le_max_left (pushes q₁) (pushes q₂); omega)
  | goto f => simp [TM2.stepAux, pushes]
  | halt => simp [TM2.stepAux, pushes]

end pushes

/-- The largest number of pushes one step of a machine can make. -/
noncomputable def maxPush (tm : FinTM2) : ℕ :=
  (@Finset.univ tm.Λ tm.ΛFin).sup fun l => pushes (tm.m l)

theorem step_length (tm : FinTM2) (c c' : TM2.Cfg tm.Γ tm.Λ tm.σ)
    (h : TM2.step tm.m c = some c') (k : tm.K) :
    (c'.stk k).length ≤ (c.stk k).length + maxPush tm := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => simp [TM2.step] at h
  | some l =>
    simp only [TM2.step, Option.some.injEq] at h
    subst h
    refine (stepAux_length _ _ _ _).trans ?_
    have : pushes (tm.m l) ≤ maxPush tm :=
      Finset.le_sup (f := fun l => pushes (tm.m l)) (@Finset.mem_univ tm.Λ tm.ΛFin l)
    simpa using this

theorem run_length (tm : FinTM2) (k : tm.K) :
    ∀ (n : ℕ) (a b : TM2.Cfg tm.Γ tm.Λ tm.σ),
      (flip bind (TM2.step tm.m))^[n] (some a) = some b →
      (b.stk k).length ≤ (a.stk k).length + maxPush tm * n := by
  intro n
  induction n with
  | zero =>
    intro a b hab
    have : a = b := Option.some.inj hab
    rw [this]; simp
  | succ n ih =>
    intro a b hab
    rw [Function.iterate_succ_apply] at hab
    cases hfa : TM2.step tm.m a with
    | none =>
      have e : flip bind (TM2.step tm.m) (some a) = none := hfa
      rw [e, iterate_none] at hab
      exact absurd hab (by simp)
    | some c =>
      have e : flip bind (TM2.step tm.m) (some a) = some c := hfa
      rw [e] at hab
      have h1 := ih c b hab
      have h2 := step_length tm a c hfa k
      rw [Nat.mul_succ]; omega

theorem initList_eq (tm : FinTM2) (s : List (tm.Γ tm.k₀)) :
    initList tm s =
      (⟨some tm.main, tm.initialState, Function.update (fun _ => []) tm.k₀ s⟩ :
        TM2.Cfg tm.Γ tm.Λ tm.σ) := by
  unfold initList
  congr 1
  funext k
  by_cases h : k = tm.k₀
  · subst h; simp
  · simp [h]

theorem haltList_eq (tm : FinTM2) (s : List (tm.Γ tm.k₁)) :
    haltList tm s =
      (⟨none, tm.initialState, Function.update (fun _ => []) tm.k₁ s⟩ :
        TM2.Cfg tm.Γ tm.Λ tm.σ) := by
  unfold haltList
  congr 1
  funext k
  by_cases h : k = tm.k₁
  · subst h; simp
  · simp [h]

theorem eval_mono (p : Polynomial ℕ) {x y : ℕ} (h : x ≤ y) : p.eval x ≤ p.eval y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval_add, Polynomial.eval_add]; exact add_le_add hp hq
  | monomial d c =>
    rw [Polynomial.eval_monomial, Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

end PEqualNP.Library.Machines
end


-- ==== PEqualNP.Library.Machines.Transducer
section

/-!
# A machine that runs a finite-state transducer over its input

Helper module (proofs only, no statement may use it).

A finite-state transducer reads the input from the first symbol on, keeps a state from a finite
set, and for each symbol read writes at most one output symbol (`fstRun`) or at most two
(`fstRun2`); at the end of the input it may write one more symbol depending on the final state.

The machine `trM` has three stacks: input, temporary, output. Loop A pops the input and pushes
on the temporary stack the pair (transducer state, symbol read) while updating the transducer
state, which is kept in the internal state of the machine; at the end of the input it pushes the
pair (final state, no symbol) and resets the internal state. The temporary stack now holds the
trace of the transducer, last step on top. Loop B pops the trace and writes the output of each
step on the output stack, which restores the original order. It takes `2 * length + 3` steps.

A push needs a total function from the internal state to the symbol pushed, so the machine takes
a default output symbol `d` that is never actually written. With no output symbol at all
(`d = none`) nothing is ever written.
-/

namespace PEqualNP.Library.Machines

open Turing

/-- The output of a finite-state transducer: in state `q` reading `a` it moves to `(δ q a).1`
and writes `(δ q a).2` if any; at the end of the input it writes `fin q` if any. -/
def fstRun {Γ₀ Γ₁ Q : Type} (δ : Q → Γ₀ → Q × Option Γ₁) (fin : Q → Option Γ₁) :
    Q → List Γ₀ → List Γ₁
  | q, [] => (fin q).toList
  | q, a :: l => (δ q a).2.toList ++ fstRun δ fin (δ q a).1 l

/-- The output of a finite-state transducer that may write two symbols per step: in state `q`
reading `a` it moves to `(δ q a).1` and writes `(δ q a).2.1` if any, then `(δ q a).2.2` if any;
at the end of the input it writes `fin q` if any. -/
def fstRun2 {Γ₀ Γ₁ Q : Type} (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin : Q → Option Γ₁) :
    Q → List Γ₀ → List Γ₁
  | q, [] => (fin q).toList
  | q, a :: l => (δ q a).2.1.toList ++ (δ q a).2.2.toList ++ fstRun2 δ fin (δ q a).1 l

theorem fstRun_eq_fstRun2 {Γ₀ Γ₁ Q : Type} (δ : Q → Γ₀ → Q × Option Γ₁) (fin : Q → Option Γ₁)
    (q : Q) (l : List Γ₀) :
    fstRun δ fin q l = fstRun2 (fun q a => ((δ q a).1, (δ q a).2, none)) fin q l := by
  induction l generalizing q with
  | nil => rfl
  | cons a l ih => simp [fstRun, fstRun2, ih]

/-- The three stacks: input, temporary, output. -/
inductive TrK : Type
  | inp | tmp | out
  deriving DecidableEq

instance : Fintype TrK :=
  Fintype.ofList [.inp, .tmp, .out] (fun x => by cases x <;> simp)

variable {Γ₀ Γ₁ Q : Type}

/-- Stack alphabets: the temporary stack holds pairs (transducer state, symbol read if any). -/
@[reducible] def TrΓ (Γ₀ Γ₁ Q : Type) : TrK → Type
  | .inp => Γ₀
  | .tmp => Q × Option Γ₀
  | .out => Γ₁

/-- The internal state: transducer state, symbol read, whether the last pop found a symbol. -/
abbrev TrS (Γ₀ Q : Type) : Type := Q × Option Γ₀ × Bool

/-- First symbol written at a step of the trace. -/
def trO1 (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin : Q → Option Γ₁) :
    Q × Option Γ₀ → Option Γ₁
  | (q, some a) => (δ q a).2.1
  | (q, none) => fin q

/-- Second symbol written at a step of the trace. -/
def trO2 (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) : Q × Option Γ₀ → Option Γ₁
  | (q, some a) => (δ q a).2.2
  | (_, none) => none

/-- Everything written at a step of the trace. -/
def trOut (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin : Q → Option Γ₁)
    (e : Q × Option Γ₀) : List Γ₁ :=
  (trO1 δ fin e).toList ++ (trO2 δ e).toList

/-- The trace of the transducer: the state before each step with the symbol read, then the final
state. -/
def trTrace (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) : Q → List Γ₀ → List (Q × Option Γ₀)
  | q, [] => [(q, none)]
  | q, a :: l => (q, some a) :: trTrace δ (δ q a).1 l

theorem trTrace_length (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (q : Q) (l : List Γ₀) :
    (trTrace δ q l).length = l.length + 1 := by
  induction l generalizing q with
  | nil => rfl
  | cons a l ih => simp [trTrace, ih]

theorem trTrace_out (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin : Q → Option Γ₁) (q : Q)
    (l : List Γ₀) : (trTrace δ q l).flatMap (trOut δ fin) = fstRun2 δ fin q l := by
  induction l generalizing q with
  | nil => simp [trTrace, trOut, trO1, trO2, fstRun2]
  | cons a l ih => simp [trTrace, trOut, trO1, trO2, fstRun2, ih]

/-- Write `o s` on the output when it is defined, then continue with `next`. -/
def trWrite (o : TrS Γ₀ Q → Option Γ₁) (d : Option Γ₁)
    (next : TM2.Stmt (TrΓ Γ₀ Γ₁ Q) Bool (TrS Γ₀ Q)) :
    TM2.Stmt (TrΓ Γ₀ Γ₁ Q) Bool (TrS Γ₀ Q) :=
  .branch (fun s => (o s).isSome)
    (match d with
      | some dd => .push .out (fun s => (o s).getD dd) next
      | none => next)
    next

/-- The program: label `false` reads the input and records the trace, label `true` writes the
output. -/
def trProg (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin : Q → Option Γ₁) (q₀ : Q)
    (d : Option Γ₁) : Bool → TM2.Stmt (TrΓ Γ₀ Γ₁ Q) Bool (TrS Γ₀ Q)
  | false =>
    .pop .inp (fun s o => (s.1, o, o.isSome))
      (.branch (fun s => s.2.2)
        (.push .tmp (fun s => (s.1, s.2.1))
          (.load (fun s => (match s.2.1 with
              | some a => (δ s.1 a).1
              | none => s.1, none, false))
            (.goto fun _ => false)))
        (.push .tmp (fun s => (s.1, none))
          (.load (fun _ => (q₀, none, false)) (.goto fun _ => true))))
  | true =>
    .pop .tmp (fun _ o => match o with
        | some e => (e.1, e.2, true)
        | none => (q₀, none, false))
      (.branch (fun s => s.2.2)
        (trWrite (fun s => trO2 δ (s.1, s.2.1)) d
          (trWrite (fun s => trO1 δ fin (s.1, s.2.1)) d (.goto fun _ => true)))
        .halt)

/-- The machine. -/
def trM [Fintype Γ₀] [Fintype Q] (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁)
    (fin : Q → Option Γ₁) (q₀ : Q) (d : Option Γ₁) : FinTM2 where
  K := TrK
  k₀ := .inp
  k₁ := .out
  Γ := TrΓ Γ₀ Γ₁ Q
  Λ := Bool
  main := false
  σ := TrS Γ₀ Q
  initialState := (q₀, none, false)
  Γk₀Fin := inferInstanceAs (Fintype Γ₀)
  m := trProg δ fin q₀ d

/-- The stacks: input, temporary, output. -/
def trSt (l : List Γ₀) (t : List (Q × Option Γ₀)) (u : List Γ₁) : ∀ k, List (TrΓ Γ₀ Γ₁ Q k)
  | .inp => l
  | .tmp => t
  | .out => u

theorem trSt_set_inp (l l' : List Γ₀) (t : List (Q × Option Γ₀)) (u : List Γ₁) :
    Function.update (trSt l t u) .inp l' = trSt l' t u := by
  funext k; cases k <;> simp [trSt]

theorem trSt_set_tmp (l : List Γ₀) (t t' : List (Q × Option Γ₀)) (u : List Γ₁) :
    Function.update (trSt l t u) .tmp t' = trSt l t' u := by
  funext k; cases k <;> simp [trSt]

theorem trSt_set_out (l : List Γ₀) (t : List (Q × Option Γ₀)) (u u' : List Γ₁) :
    Function.update (trSt l t u) .out u' = trSt l t u' := by
  funext k; cases k <;> simp [trSt]

theorem trSt_start (l : List Γ₀) :
    (trSt l [] [] : ∀ k, List (TrΓ Γ₀ Γ₁ Q k)) =
      Function.update (fun _ => [] : ∀ k, List (TrΓ Γ₀ Γ₁ Q k)) .inp l := by
  funext k; cases k <;> simp [trSt]

theorem trSt_end (u : List Γ₁) :
    (trSt [] [] u : ∀ k, List (TrΓ Γ₀ Γ₁ Q k)) =
      Function.update (fun _ => [] : ∀ k, List (TrΓ Γ₀ Γ₁ Q k)) .out u := by
  funext k; cases k <;> simp [trSt]

/-- Configurations of the machine. -/
abbrev TrCfg (Γ₀ Γ₁ Q : Type) : Type := TM2.Cfg (TrΓ Γ₀ Γ₁ Q) Bool (TrS Γ₀ Q)

theorem trWrite_stepAux (o : TrS Γ₀ Q → Option Γ₁) (d : Option Γ₁) (hd : ∀ _ : Γ₁, d ≠ none)
    (next : TM2.Stmt (TrΓ Γ₀ Γ₁ Q) Bool (TrS Γ₀ Q)) (s : TrS Γ₀ Q) (l : List Γ₀)
    (t : List (Q × Option Γ₀)) (u : List Γ₁) :
    TM2.stepAux (trWrite o d next) s (trSt l t u) =
      TM2.stepAux next s (trSt l t ((o s).toList ++ u)) := by
  cases ho : o s with
  | none => cases d <;> simp [trWrite, TM2.stepAux, ho]
  | some y =>
    cases d with
    | none => exact absurd rfl (hd y)
    | some dd => simp [trWrite, TM2.stepAux, ho, trSt, trSt_set_out]

variable (δ : Q → Γ₀ → Q × Option Γ₁ × Option Γ₁) (fin : Q → Option Γ₁) (q₀ : Q)
  (d : Option Γ₁)

theorem trA_cons (s : TrS Γ₀ Q) (a : Γ₀) (l : List Γ₀) (t : List (Q × Option Γ₀))
    (u : List Γ₁) :
    TM2.step (trProg δ fin q₀ d) (⟨some false, s, trSt (a :: l) t u⟩ : TrCfg Γ₀ Γ₁ Q) =
      some ⟨some false, ((δ s.1 a).1, none, false), trSt l ((s.1, some a) :: t) u⟩ := by
  simp [TM2.step, trProg, TM2.stepAux, trSt, trSt_set_inp, trSt_set_tmp]

theorem trA_nil (s : TrS Γ₀ Q) (t : List (Q × Option Γ₀)) (u : List Γ₁) :
    TM2.step (trProg δ fin q₀ d) (⟨some false, s, trSt [] t u⟩ : TrCfg Γ₀ Γ₁ Q) =
      some ⟨some true, (q₀, none, false), trSt [] ((s.1, none) :: t) u⟩ := by
  simp [TM2.step, trProg, TM2.stepAux, trSt, trSt_set_inp, trSt_set_tmp]

theorem trB_cons (hd : ∀ _ : Γ₁, d ≠ none) (s : TrS Γ₀ Q) (e : Q × Option Γ₀)
    (t : List (Q × Option Γ₀)) (u : List Γ₁) :
    TM2.step (trProg δ fin q₀ d) (⟨some true, s, trSt [] (e :: t) u⟩ : TrCfg Γ₀ Γ₁ Q) =
      some ⟨some true, (e.1, e.2, true), trSt [] t (trOut δ fin e ++ u)⟩ := by
  simp only [TM2.step, trProg, TM2.stepAux]
  have e1 : (trSt [] (e :: t) u : ∀ k, List (TrΓ Γ₀ Γ₁ Q k)) .tmp = e :: t := rfl
  rw [e1]
  simp only [List.head?_cons, List.tail_cons, Bool.cond_true]
  rw [trSt_set_tmp, trWrite_stepAux _ _ hd, trWrite_stepAux _ _ hd]
  simp [TM2.stepAux, trOut]

theorem trB_nil (s : TrS Γ₀ Q) (u : List Γ₁) :
    TM2.step (trProg δ fin q₀ d) (⟨some true, s, trSt [] [] u⟩ : TrCfg Γ₀ Γ₁ Q) =
      some ⟨none, (q₀, none, false), trSt [] [] u⟩ := by
  simp [TM2.step, trProg, TM2.stepAux, trSt, trSt_set_tmp]

theorem trLoopA (u : List Γ₁) :
    ∀ (l : List Γ₀) (t : List (Q × Option Γ₀)) (s : TrS Γ₀ Q),
      (flip bind (TM2.step (trProg δ fin q₀ d)))^[l.length + 1]
          (some (⟨some false, s, trSt l t u⟩ : TrCfg Γ₀ Γ₁ Q)) =
        some ⟨some true, (q₀, none, false), trSt [] ((trTrace δ s.1 l).reverse ++ t) u⟩ := by
  intro l
  induction l with
  | nil => intro t s; exact trA_nil δ fin q₀ d s t u
  | cons a l ih =>
    intro t s
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (trProg δ fin q₀ d))
        (some (⟨some false, s, trSt (a :: l) t u⟩ : TrCfg Γ₀ Γ₁ Q)) =
        some ⟨some false, ((δ s.1 a).1, none, false), trSt l ((s.1, some a) :: t) u⟩ :=
      trA_cons δ fin q₀ d s a l t u
    rw [e, ih]
    simp [trTrace]

theorem trLoopB (hd : ∀ _ : Γ₁, d ≠ none) :
    ∀ (t : List (Q × Option Γ₀)) (u : List Γ₁) (s : TrS Γ₀ Q),
      (flip bind (TM2.step (trProg δ fin q₀ d)))^[t.length + 1]
          (some (⟨some true, s, trSt [] t u⟩ : TrCfg Γ₀ Γ₁ Q)) =
        some ⟨none, (q₀, none, false), trSt [] [] (t.reverse.flatMap (trOut δ fin) ++ u)⟩ := by
  intro t
  induction t with
  | nil => intro u s; exact trB_nil δ fin q₀ d s u
  | cons e t ih =>
    intro u s
    rw [List.length_cons, Function.iterate_succ_apply]
    have e' : flip bind (TM2.step (trProg δ fin q₀ d))
        (some (⟨some true, s, trSt [] (e :: t) u⟩ : TrCfg Γ₀ Γ₁ Q)) =
        some ⟨some true, (e.1, e.2, true), trSt [] t (trOut δ fin e ++ u)⟩ :=
      trB_cons δ fin q₀ d hd s e t u
    rw [e', ih]
    simp [List.flatMap_append]

theorem trM_run [Fintype Γ₀] [Fintype Q] (hd : ∀ _ : Γ₁, d ≠ none) (l : List Γ₀) :
    (flip bind (TM2.step (trProg δ fin q₀ d)))^[l.length + 1 + 1 + (l.length + 1)]
        (some (initList (trM δ fin q₀ d) l)) =
      some (haltList (trM δ fin q₀ d) (fstRun2 δ fin q₀ l)) := by
  refine (congrArg (fun c => (flip bind (TM2.step (trProg δ fin q₀ d)))^[l.length + 1 + 1 +
    (l.length + 1)] (some c)) (initList_eq (trM δ fin q₀ d) l)).trans
    (Eq.trans ?_ (congrArg some (haltList_eq (trM δ fin q₀ d) (fstRun2 δ fin q₀ l))).symm)
  show (flip bind (TM2.step (trProg δ fin q₀ d)))^[l.length + 1 + 1 + (l.length + 1)]
    (some (⟨some false, (q₀, none, false), Function.update (fun _ => []) .inp l⟩ :
      TrCfg Γ₀ Γ₁ Q)) =
    some (⟨none, (q₀, none, false), Function.update (fun _ => []) .out (fstRun2 δ fin q₀ l)⟩ :
      TrCfg Γ₀ Γ₁ Q)
  have hA : (flip bind (TM2.step (trProg δ fin q₀ d)))^[l.length + 1]
      (some (⟨some false, (q₀, none, false), trSt l [] []⟩ : TrCfg Γ₀ Γ₁ Q)) =
      some ⟨some true, (q₀, none, false), trSt [] (trTrace δ q₀ l).reverse []⟩ := by
    have := trLoopA δ fin q₀ d [] l [] (q₀, none, false)
    rw [List.append_nil] at this
    exact this
  have hB : (flip bind (TM2.step (trProg δ fin q₀ d)))^[l.length + 1 + 1]
      (some (⟨some true, (q₀, none, false), trSt [] (trTrace δ q₀ l).reverse []⟩ :
        TrCfg Γ₀ Γ₁ Q)) =
      some ⟨none, (q₀, none, false), trSt [] [] (fstRun2 δ fin q₀ l)⟩ := by
    have := trLoopB δ fin q₀ d hd (trTrace δ q₀ l).reverse [] (q₀, none, false)
    rw [List.length_reverse, trTrace_length, List.reverse_reverse, trTrace_out,
      List.append_nil] at this
    exact this
  rw [Function.iterate_add_apply, ← trSt_start, hA, hB, trSt_end]

/-- A function whose encoded output is produced from the encoded input by a finite-state
transducer writing at most two symbols per step is computable in linear time. -/
theorem fst2_polyTime {α β αΓ βΓ Q : Type} [Fintype αΓ] [Fintype Q] (ea : α → List αΓ)
    (eb : β → List βΓ) (f : α → β) (δ : Q → αΓ → Q × Option βΓ × Option βΓ)
    (fin : Q → Option βΓ) (q₀ : Q) (h : ∀ a, eb (f a) = fstRun2 δ fin q₀ (ea a)) :
    Nonempty (Turing.TM2ComputableInPolyTime ea eb f) := by
  classical
  let d : Option βΓ := if h : Nonempty βΓ then some (Classical.choice h) else none
  have hd : ∀ _ : βΓ, d ≠ none := by
    intro y
    have hn : Nonempty βΓ := ⟨y⟩
    simp [d, hn]
  exact ⟨{
    tm := trM δ fin q₀ d
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 3
    outputsFun := fun a =>
      { steps := (ea a).length + 1 + 1 + ((ea a).length + 1)
        evals_in_steps := by
          have hm : ∀ (γ : Type) (l : List γ), List.map (Equiv.refl γ).invFun l = l :=
            fun γ l => by simp
          have := trM_run δ fin q₀ d hd (ea a)
          exact (congrArg (fun l => (flip bind (TM2.step (trProg δ fin q₀ d)))^[(ea a).length +
            1 + 1 + ((ea a).length + 1)] (some (initList (trM δ fin q₀ d) l)))
            (hm αΓ (ea a))).trans
            (this.trans (congrArg (fun l => some (haltList (trM δ fin q₀ d) l))
              ((h a).symm.trans (hm βΓ (eb (f a))).symm)))
        steps_le_m := by
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]
          omega } }⟩

/-- A function whose encoded output is produced from the encoded input by a finite-state
transducer (at most one output symbol per input symbol, plus at most one at the end) is
computable in linear time. -/
theorem fst_polyTime {α β αΓ βΓ Q : Type} [Fintype αΓ] [Fintype Q] (ea : α → List αΓ)
    (eb : β → List βΓ) (f : α → β) (δ : Q → αΓ → Q × Option βΓ) (fin : Q → Option βΓ) (q₀ : Q)
    (h : ∀ a, eb (f a) = fstRun δ fin q₀ (ea a)) :
    Nonempty (Turing.TM2ComputableInPolyTime ea eb f) :=
  fst2_polyTime ea eb f (fun q a => ((δ q a).1, (δ q a).2, none)) fin q₀
    (fun a => (h a).trans (fstRun_eq_fstRun2 δ fin q₀ (ea a)))

end PEqualNP.Library.Machines
end


-- ==== PEqualNP.TMC.NatOps
section

/-!
# TMC number operations: arithmetic on `encodeNat` by finite-state transducers

`encodeNat m = (Nat.bits m).flatMap (fun b => [true, b]) ++ [false]` (least significant bit first).
-/

namespace TMC.NatOps
open PEqualNP.CircuitLowerBounds PEqualNP.Library.Machines

/-- Increment on a little-endian bit list. -/
def inc : List Bool → List Bool
  | [] => [true]
  | false :: t => true :: t
  | true :: t => false :: inc t

theorem bits_succ (m : ℕ) : Nat.bits (m + 1) = inc (Nat.bits m) := by
  induction m using Nat.binaryRec with
  | zero => simp [inc]
  | bit b k ih =>
    cases b
    · -- m = 2k: m + 1 = bit true k
      have h1 : Nat.bit false k + 1 = Nat.bit true k := by simp [Nat.bit]
      rw [h1, Nat.bits_append_bit _ _ (by simp)]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [inc]
      · rw [Nat.bits_append_bit _ _ (by intro h; omega)]; rfl
    · -- m = 2k+1: m + 1 = bit false (k+1)
      have h1 : Nat.bit true k + 1 = Nat.bit false (k + 1) := by simp [Nat.bit]; omega
      rw [h1, Nat.bits_append_bit _ _ (by simp), Nat.bits_append_bit _ _ (by simp), ih]
      rfl

/-- Transducer states: `wait c` expects a marker, `bit c` expects a bit (carry `c`), `done`. -/
inductive St | wait (c : Bool) | bit (c : Bool) | done
  deriving DecidableEq, Fintype

/-- One step of the incrementer. -/
def δ : St → Bool → St × Option Bool × Option Bool
  | .wait c, true => (.bit c, none, none)
  | .wait c, false => (.done, if c then some true else none, if c then some true else none)
  | .bit c, b => (.wait (b && c), some true, some (b != c))
  | .done, _ => (.done, none, none)

def fin : St → Option Bool
  | .done => some false
  | _ => none

/-- The pairs of an incremented list with carry. -/
def incc : Bool → List Bool → List Bool
  | false, l => l
  | true, l => inc l

theorem run_pairs (c : Bool) (xs : List Bool) :
    fstRun2 δ fin (.wait c) (xs.flatMap (fun b => [true, b]) ++ [false]) =
      (incc c xs).flatMap (fun b => [true, b]) ++ [false] := by
  induction xs generalizing c with
  | nil => cases c <;> simp [fstRun2, δ, fin, incc, inc]
  | cons b t ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, fstRun2, δ]
    rw [ih]
    cases b <;> cases c <;> simp [incc, inc]

/-- Increment is polynomial-time on `encodeNat`. -/
theorem succ_polyTime : PEqualNP.Library.ComputableInPolyTime encodeNat encodeNat (· + 1) := by
  refine fst2_polyTime encodeNat encodeNat (· + 1) δ fin (.wait true) (fun m => ?_)
  simp only [encodeNat]
  rw [run_pairs, bits_succ]
  rfl

end TMC.NatOps

#print axioms TMC.NatOps.succ_polyTime
end


-- ==== PEqualNP.TMC.Conv
section

/-! # Encoding converters: raw `Nat.bits`, unary, and `encodeNat`

Generic loops (any number of stacks):
* `inL`  : raw bits `D` on `a`  ↦ `(pairs D).reverse` pushed on `b`
* `outL` : `pairs D ++ false :: R` on `a` ↦ `D.reverse` pushed on `b`
* `incP` : in-place binary increment of raw little-endian bits on `X` (scratch `T`)
* `cntL` : count a unary block `true^a false` on `U` into the counter on `X`
-/

namespace TMC.Conv
open TMC Prog TMC.Add TMC.ZipNat PEqualNP.CircuitLowerBounds

variable {n : ℕ}

theorem upd_self_of (S : BS n) (a : Fin n) (x : List Bool) (h : S a = x) : Function.update S a x = S := by
  rw [← h, Function.update_eq_self]

/-! ### raw bits → reversed pairs -/

def inB (a b : Fin n) : BB n := TMC.B.popA a (TMC.B.pushC b true (TMC.B.pushA b (TMC.B.peekA a .done)))

theorem inL_run (a b : Fin n) (hab : a ≠ b) : ∀ (D : List Bool) (S : BS n), S a = D →
    ∃ t, t ≤ 2 * D.length + 1 ∧
      Run (.whil full (.blk (inB a b)) : BP n) ((S a).head?, S)
        (none, Function.update (Function.update S a []) b ((pairs D).reverse ++ S b)) t
  | [], S, h => ⟨1, le_refl _, by
      refine Run.reto (Run.whil_f (by simp [h, full])) ?_
      rw [h]
      simp only [List.head?_nil, pairs, List.flatMap_nil, List.reverse_nil, List.nil_append]
      rw [upd_self_of S a [] h, Function.update_eq_self]⟩
  | x :: D, S, h => by
      let S' := Function.update (Function.update S a D) b (x :: true :: S b)
      obtain ⟨t', ht', hr⟩ := inL_run a b hab D S' (by simp [S', Function.update_apply, hab])
      refine ⟨1 + t' + 1, by simp; omega, ?_⟩
      have hb : Blk.run (inB a b) ((S a).head?, S) = ((S' a).head?, S') := by
        simp only [inB, TMC.B.popA, TMC.B.pushC, TMC.B.pushA, TMC.B.peekA, Blk.run, h]
        congr 1
        · simp [S', Function.update_apply, hab]
        · funext k; simp only [S', Function.update_apply]; split_ifs <;> simp_all
      have e : Function.update (Function.update S' a []) b ((pairs D).reverse ++ S' b) =
          Function.update (Function.update S a []) b ((pairs (x :: D)).reverse ++ S b) := by
        funext k; simp only [S', Function.update_apply]; split_ifs <;> simp_all [pairs]
      rw [← e]
      exact Run.whil_t (by simp [h, full]) (hb ▸ Run.blk _ _) hr

/-! ### pairs → reversed raw bits -/

def outB (a b : Fin n) : BB n := TMC.B.popA a (TMC.B.popA a (TMC.B.pushA b (TMC.B.peekA a .done)))

theorem outL_run (a b : Fin n) (hab : a ≠ b) (R : List Bool) : ∀ (D : List Bool) (S : BS n),
    S a = pairs D ++ false :: R →
    ∃ t, t ≤ 2 * D.length + 1 ∧
      Run (.whil (accSat id) (.blk (outB a b)) : BP n) ((S a).head?, S)
        (some false, Function.update (Function.update S a (false :: R)) b (D.reverse ++ S b)) t
  | [], S, h => ⟨1, le_refl _, by
      have h' : S a = false :: R := by simpa [pairs] using h
      refine Run.reto (Run.whil_f (by simp [h', accSat])) ?_
      rw [h']
      simp only [List.head?_cons, List.reverse_nil, List.nil_append]
      rw [upd_self_of S a _ h', Function.update_eq_self]⟩
  | x :: D, S, h => by
      have h' : S a = true :: x :: (pairs D ++ false :: R) := by simpa [pairs] using h
      let S' := Function.update (Function.update S a (pairs D ++ false :: R)) b (x :: S b)
      obtain ⟨t', ht', hr⟩ := outL_run a b hab R D S' (by simp [S', Function.update_apply, hab])
      refine ⟨1 + t' + 1, by simp; omega, ?_⟩
      have hb : Blk.run (outB a b) ((S a).head?, S) = ((S' a).head?, S') := by
        simp only [outB, TMC.B.popA, TMC.B.pushA, TMC.B.peekA, Blk.run, h']
        congr 1
        · simp [S', Function.update_apply, hab]
        · funext k; simp only [S', Function.update_apply]; split_ifs <;> simp_all
      have e : Function.update (Function.update S' a (false :: R)) b (D.reverse ++ S' b) =
          Function.update (Function.update S a (false :: R)) b ((x :: D).reverse ++ S b) := by
        funext k; simp only [S', Function.update_apply]; split_ifs <;> simp_all
      rw [← e]
      exact Run.whil_t (by simp [h', accSat]) (hb ▸ Run.blk _ _) hr

/-! ### in-place increment -/

theorem inc_eq : ∀ D : List Bool,
    List.replicate (D.takeWhile id).length false ++ true :: (D.dropWhile id).tail = NatOps.inc D
  | [] => rfl
  | false :: t => by simp [NatOps.inc]
  | true :: t => by
      simp only [List.takeWhile_cons, List.dropWhile_cons, id, ite_true, List.length_cons,
        List.replicate_succ, List.cons_append, NatOps.inc]
      rw [← inc_eq t]

def incB (X T : Fin n) : BB n := TMC.B.popA X (TMC.B.pushC T false (TMC.B.peekA X .done))

theorem incL_run (X T : Fin n) (hXT : X ≠ T) : ∀ (D : List Bool) (S : BS n), S X = D →
    ∃ t, t ≤ 2 * D.length + 1 ∧
      Run (.whil (accSat id) (.blk (incB X T)) : BP n) ((S X).head?, S)
        ((D.dropWhile id).head?, Function.update (Function.update S X (D.dropWhile id)) T
          (List.replicate (D.takeWhile id).length false ++ S T)) t
  | [], S, h => ⟨1, le_refl _, by
      refine Run.reto (Run.whil_f (by simp [h, accSat])) ?_
      simp only [List.dropWhile_nil, List.takeWhile_nil, List.length_nil, List.replicate_zero,
        List.nil_append, h, List.head?_nil]
      rw [upd_self_of S X [] h, Function.update_eq_self]⟩
  | false :: D, S, h => ⟨1, by simp, by
      refine Run.reto (Run.whil_f (by simp [h, accSat])) ?_
      simp only [List.dropWhile_cons, List.takeWhile_cons, id, Bool.false_eq_true, ite_false,
        List.length_nil, List.replicate_zero, List.nil_append, h]
      rw [upd_self_of S X _ h, Function.update_eq_self]⟩
  | true :: D, S, h => by
      let S' := Function.update (Function.update S X D) T (false :: S T)
      obtain ⟨t', ht', hr⟩ := incL_run X T hXT D S' (by simp [S', Function.update_apply, hXT])
      refine ⟨1 + t' + 1, by simp; omega, ?_⟩
      have hb : Blk.run (incB X T) ((S X).head?, S) = ((S' X).head?, S') := by
        simp only [incB, TMC.B.popA, TMC.B.pushC, TMC.B.peekA, Blk.run, h]
        congr 1
        · simp [S', Function.update_apply, hXT]
        · funext k; simp only [S', Function.update_apply]; split_ifs <;> simp_all
      have e : Function.update (Function.update S' X (D.dropWhile id)) T
            (List.replicate (D.takeWhile id).length false ++ S' T) =
          Function.update (Function.update S X ((true :: D).dropWhile id)) T
            (List.replicate ((true :: D).takeWhile id).length false ++ S T) := by
        funext k; simp only [S', Function.update_apply]
        split_ifs <;> simp_all [List.replicate_succ']
      rw [← e]
      simp only [List.dropWhile_cons, id, ite_true]
      exact Run.whil_t (by simp [h, accSat]) (hb ▸ Run.blk _ _) hr

def incP (X T : Fin n) : BP n :=
  .seq (.blk (TMC.B.peekA X .done)) (.seq (.whil (accSat id) (.blk (incB X T)))
    (.seq (.blk (TMC.B.popA X (TMC.B.pushC X true .done))) (moveTo T [X])))

theorem incP_run (X T : Fin n) (hXT : X ≠ T) (v : Option Bool) (S : BS n) (hT : S T = []) :
    ∃ t, t ≤ 4 * (S X).length + 6 ∧
      Run (incP X T) (v, S) (none, Function.update S X (NatOps.inc (S X))) t := by
  obtain ⟨D, hD⟩ : ∃ D, S X = D := ⟨_, rfl⟩
  rw [hD]
  have h1 := Run.blk (TMC.B.peekA X .done : BB n) (v, S)
  have e1 : Blk.run (TMC.B.peekA X .done : BB n) (v, S) = ((S X).head?, S) := by
    simp [TMC.B.peekA, Blk.run]
  rw [e1] at h1
  obtain ⟨t2, ht2, h2⟩ := incL_run X T hXT D S hD
  set S2 := Function.update (Function.update S X (D.dropWhile id)) T
    (List.replicate (D.takeWhile id).length false ++ S T) with hS2
  have h3 := Run.blk (TMC.B.popA X (TMC.B.pushC X true .done) : BB n) ((D.dropWhile id).head?, S2)
  set S3 := Function.update (Function.update S X (true :: (D.dropWhile id).tail)) T
    (List.replicate (D.takeWhile id).length false) with hS3
  have e3 : Blk.run (TMC.B.popA X (TMC.B.pushC X true .done) : BB n) ((D.dropWhile id).head?, S2) =
      ((D.dropWhile id).head?, S3) := by
    simp only [TMC.B.popA, TMC.B.pushC, Blk.run]
    congr 1
    · simp [hS2, Function.update_apply, hXT]
    · funext k; simp only [hS2, hS3, Function.update_apply]; split_ifs <;> simp_all
  rw [e3] at h3
  have h4 := moveTo_run T [X] (by simp [hXT.symm]) (by simp) ((D.dropWhile id).head?) S3
  have e4 : moveToS T [X] S3 = Function.update S X (NatOps.inc D) := by
    funext k; simp only [moveToS, hS3, Function.update_apply, List.mem_singleton]
    rw [← inc_eq D]
    split_ifs <;> simp_all
  rw [e4] at h4
  refine ⟨_, ?_, Run.seq h1 (Run.seq h2 (Run.seq h3 h4))⟩
  have l1 : (D.takeWhile id).length ≤ D.length := (List.takeWhile_prefix _).length_le
  simp [hS3, hXT.symm]
  omega

/-! ### counting a unary block into a binary counter -/

theorem length_inc_le : ∀ D : List Bool, (NatOps.inc D).length ≤ D.length + 1
  | [] => by simp [NatOps.inc]
  | false :: t => by simp [NatOps.inc]
  | true :: t => by simp [NatOps.inc]; exact length_inc_le t

theorem length_bits_le (m : ℕ) : (Nat.bits m).length ≤ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [NatOps.bits_succ]; exact (length_inc_le _).trans (by omega)

def cntL (U X T : Fin n) : BP n :=
  .whil (accSat id) (.seq (.blk (TMC.B.popA U .done)) (.seq (incP X T) (.blk (TMC.B.peekA U .done))))

theorem cntL_run (U X T : Fin n) (hUX : U ≠ X) (hUT : U ≠ T) (hXT : X ≠ T) (R : List Bool) :
    ∀ (a m : ℕ) (S : BS n), S U = List.replicate a true ++ false :: R → S X = Nat.bits m → S T = [] →
    ∃ t, t ≤ a * (4 * (m + a) + 9) + 1 ∧
      Run (cntL U X T) ((S U).head?, S)
        (some false, Function.update (Function.update S U (false :: R)) X (Nat.bits (m + a))) t
  | 0, m, S, hU, hX, _ => ⟨1, by simp, by
      have hU' : S U = false :: R := by simpa using hU
      refine Run.reto (Run.whil_f (by simp [hU', accSat])) ?_
      rw [hU', upd_self_of S U _ hU', Nat.add_zero, upd_self_of S X _ hX]; rfl⟩
  | a + 1, m, S, hU, hX, hT => by
      have hU' : S U = true :: (List.replicate a true ++ false :: R) := by
        simpa [List.replicate_succ] using hU
      let S1 := Function.update S U (List.replicate a true ++ false :: R)
      have h1 := Run.blk (TMC.B.popA U .done : BB n) ((S U).head?, S)
      have e1 : Blk.run (TMC.B.popA U .done : BB n) ((S U).head?, S) = (some true, S1) := by
        simp [TMC.B.popA, Blk.run, hU', S1]
      rw [e1] at h1
      obtain ⟨t2, ht2, h2⟩ := incP_run X T hXT (some true) S1 (by simp [S1, hUT.symm, hT])
      have hX1 : S1 X = Nat.bits m := by simp [S1, hUX.symm, hX]
      rw [hX1] at h2 ht2
      rw [← NatOps.bits_succ] at h2
      let S2 := Function.update S1 X (Nat.bits (m + 1))
      have h3 := Run.blk (TMC.B.peekA U .done : BB n) (none, S2)
      have e3 : Blk.run (TMC.B.peekA U .done : BB n) (none, S2) = ((S2 U).head?, S2) := by
        simp [TMC.B.peekA, Blk.run]
      rw [e3] at h3
      obtain ⟨t4, ht4, h4⟩ := cntL_run U X T hUX hUT hXT R a (m + 1) S2
        (by simp [S2, S1, hUX]) (by simp [S2]) (by simp [S2, S1, hXT.symm, hUT.symm, hT])
      have e : Function.update (Function.update S2 U (false :: R)) X (Nat.bits (m + 1 + a)) =
          Function.update (Function.update S U (false :: R)) X (Nat.bits (m + (a + 1))) := by
        rw [show m + 1 + a = m + (a + 1) by omega]
        funext k; simp only [S2, S1, Function.update_apply]; split_ifs <;> simp_all
      rw [e] at h4
      refine ⟨_, ?_, Run.whil_t (by simp [hU', accSat]) (Run.seq h1 (Run.seq h2 h3)) h4⟩
      have lb := length_bits_le m
      nlinarith

end TMC.Conv
end


-- ==== PEqualNP.Library.Machines.Compose
section

/-!
# Running one machine after another

Helper module (proofs only, no statement may use it).

Given machines `M1` and `M2` and a map `φ` from the output alphabet of `M1` to the input alphabet
of `M2`, `comp M1 M2 φ d` keeps the stacks of both machines side by side, plus one temporary
stack. It runs `M1`; where `M1` would halt it moves the output stack of `M1` onto the temporary
stack (which reverses it) and from there onto the input stack of `M2` (which restores the order),
translating each symbol by `φ`; then it runs `M2`.

A push needs a total function from the internal state to the symbol pushed, so the transfer
needs some symbol `d` of the input alphabet of `M2` as a default that is never actually written.
When that alphabet is empty there is nothing to move and the transfer is a single jump.
-/

namespace PEqualNP.Library.Machines

open Turing

section update

variable {ι : Type} [DecidableEq ι] {β : ι → Type}

theorem update3_fst (E : ∀ i, β i) {a b c : ι} (hab : a ≠ b) (hac : a ≠ c)
    (x x' : β a) (y : β b) (z : β c) :
    Function.update (Function.update (Function.update (Function.update E a x) b y) c z) a x' =
      Function.update (Function.update (Function.update E a x') b y) c z := by
  rw [Function.update_comm hac.symm, Function.update_comm hab.symm, Function.update_idem]

theorem update3_snd (E : ∀ i, β i) {a b c : ι} (hbc : b ≠ c)
    (x : β a) (y y' : β b) (z : β c) :
    Function.update (Function.update (Function.update (Function.update E a x) b y) c z) b y' =
      Function.update (Function.update (Function.update E a x) b y') c z := by
  rw [Function.update_comm hbc.symm, Function.update_idem]

end update

variable (M1 M2 : FinTM2)

/-- The stacks: one temporary stack, the stacks of `M1`, the stacks of `M2`. -/
abbrev CK : Type := Option (M1.K ⊕ M2.K)

/-- The stack alphabets. The temporary stack holds input symbols of `M2`. -/
@[reducible] def CΓ : CK M1 M2 → Type
  | none => M2.Γ M2.k₀
  | some (Sum.inl k) => M1.Γ k
  | some (Sum.inr k) => M2.Γ k

/-- The labels: those of `M1`, those of `M2`, and the two transfer loops. -/
abbrev CΛ : Type := M1.Λ ⊕ M2.Λ ⊕ Bool

/-- The internal state: that of `M1`, that of `M2`, and one symbol in transit. -/
abbrev Cσ : Type := M1.σ × M2.σ × Option (M2.Γ M2.k₀)

variable {M1 M2}

/-- A statement of `M1` inside the composite. Halting becomes a jump to the transfer. -/
def tr1 : TM2.Stmt M1.Γ M1.Λ M1.σ → TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
  | .push k f q => .push (some (Sum.inl k)) (fun s => f s.1) (tr1 q)
  | .peek k f q => .peek (some (Sum.inl k)) (fun s o => (f s.1 o, s.2)) (tr1 q)
  | .pop k f q => .pop (some (Sum.inl k)) (fun s o => (f s.1 o, s.2)) (tr1 q)
  | .load a q => .load (fun s => (a s.1, s.2)) (tr1 q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (tr1 q₁) (tr1 q₂)
  | .goto f => .goto (fun s => Sum.inl (f s.1))
  | .halt => .goto (fun _ => Sum.inr (Sum.inr false))

/-- A statement of `M2` inside the composite. -/
def tr2 : TM2.Stmt M2.Γ M2.Λ M2.σ → TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
  | .push k f q => .push (some (Sum.inr k)) (fun s => f s.2.1) (tr2 q)
  | .peek k f q => .peek (some (Sum.inr k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (tr2 q)
  | .pop k f q => .pop (some (Sum.inr k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (tr2 q)
  | .load a q => .load (fun s => (s.1, a s.2.1, s.2.2)) (tr2 q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.1) (tr2 q₁) (tr2 q₂)
  | .goto f => .goto (fun s => Sum.inr (Sum.inl (f s.2.1)))
  | .halt => .halt

variable (M1 M2)

/-- First transfer loop: output stack of `M1` to the temporary stack. -/
def tA (φ : M1.Γ M1.k₁ → M2.Γ M2.k₀) :
    Option (M2.Γ M2.k₀) → TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
  | none => .goto (fun _ => Sum.inr (Sum.inl M2.main))
  | some d =>
    .pop (some (Sum.inl M1.k₁)) (fun s o => (s.1, s.2.1, o.map φ))
      (.branch (fun s => s.2.2.isSome)
        (.push none (fun s => s.2.2.getD d) (.goto fun _ => Sum.inr (Sum.inr false)))
        (.goto fun _ => Sum.inr (Sum.inr true)))

/-- Second transfer loop: the temporary stack to the input stack of `M2`. -/
def tB : Option (M2.Γ M2.k₀) → TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
  | none => .goto (fun _ => Sum.inr (Sum.inl M2.main))
  | some d =>
    .pop none (fun s o => (s.1, s.2.1, o))
      (.branch (fun s => s.2.2.isSome)
        (.push (some (Sum.inr M2.k₀)) (fun s => s.2.2.getD d)
          (.goto fun _ => Sum.inr (Sum.inr true)))
        (.goto fun _ => Sum.inr (Sum.inl M2.main)))

/-- The program of the composite. -/
def prog (φ : M1.Γ M1.k₁ → M2.Γ M2.k₀) (d : Option (M2.Γ M2.k₀)) :
    CΛ M1 M2 → TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
  | Sum.inl l => tr1 (M1.m l)
  | Sum.inr (Sum.inl l) => tr2 (M2.m l)
  | Sum.inr (Sum.inr false) => tA M1 M2 φ d
  | Sum.inr (Sum.inr true) => tB M1 M2 d

/-- The composite machine. -/
def comp (φ : M1.Γ M1.k₁ → M2.Γ M2.k₀) (d : Option (M2.Γ M2.k₀)) : FinTM2 :=
  haveI := M1.kFin
  haveI := M2.kFin
  haveI := M1.ΛFin
  haveI := M2.ΛFin
  haveI := M1.σFin
  haveI := M2.σFin
  haveI := M2.Γk₀Fin
  { K := CK M1 M2
    k₀ := some (Sum.inl M1.k₀)
    k₁ := some (Sum.inr M2.k₁)
    Γ := CΓ M1 M2
    Λ := CΛ M1 M2
    main := Sum.inl M1.main
    σ := Cσ M1 M2
    initialState := (M1.initialState, M2.initialState, none)
    Γk₀Fin := M1.Γk₀Fin
    m := prog M1 M2 φ d }

variable {M1 M2}

/-- The stacks of `M1` inside the composite, everything else empty. -/
def embStk1 (S : ∀ k, List (M1.Γ k)) : ∀ k, List (CΓ M1 M2 k)
  | none => []
  | some (Sum.inl k) => S k
  | some (Sum.inr _) => []

/-- The stacks of `M2` inside the composite, everything else empty. -/
def embStk2 (S : ∀ k, List (M2.Γ k)) : ∀ k, List (CΓ M1 M2 k)
  | none => []
  | some (Sum.inl _) => []
  | some (Sum.inr k) => S k

theorem embStk1_update (S : ∀ k, List (M1.Γ k)) (k : M1.K) (x : List (M1.Γ k)) :
    (embStk1 (Function.update S k x) : ∀ k, List (CΓ M1 M2 k)) =
      Function.update (embStk1 S) (some (Sum.inl k)) x := by
  funext j
  rcases j with _ | j | j
  · rw [Function.update_of_ne (by simp)]; rfl
  · by_cases h : j = k
    · subst h
      rw [Function.update_self]
      show Function.update S j x j = x
      rw [Function.update_self]
    · rw [Function.update_of_ne (by simpa using h)]
      show Function.update S k x j = S j
      rw [Function.update_of_ne h]
  · rw [Function.update_of_ne (by simp)]; rfl

theorem embStk2_update (S : ∀ k, List (M2.Γ k)) (k : M2.K) (x : List (M2.Γ k)) :
    (embStk2 (Function.update S k x) : ∀ k, List (CΓ M1 M2 k)) =
      Function.update (embStk2 S) (some (Sum.inr k)) x := by
  funext j
  rcases j with _ | j | j
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · by_cases h : j = k
    · subst h
      rw [Function.update_self]
      show Function.update S j x j = x
      rw [Function.update_self]
    · rw [Function.update_of_ne (by simpa using h)]
      show Function.update S k x j = S j
      rw [Function.update_of_ne h]

theorem embStk1_nil :
    (embStk1 (fun _ => []) : ∀ k, List (CΓ M1 M2 k)) = fun _ => [] := by
  funext j; rcases j with _ | j | j <;> rfl

theorem embStk2_nil :
    (embStk2 (fun _ => []) : ∀ k, List (CΓ M1 M2 k)) = fun _ => [] := by
  funext j; rcases j with _ | j | j <;> rfl

/-- A configuration of `M1` inside the composite; a halted `M1` stands at the transfer. -/
def emb1 (w : M2.σ × Option (M2.Γ M2.k₀)) (c : TM2.Cfg M1.Γ M1.Λ M1.σ) :
    TM2.Cfg (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2) :=
  ⟨some (c.l.elim (Sum.inr (Sum.inr false)) Sum.inl), (c.var, w), embStk1 c.stk⟩

/-- A configuration of `M2` inside the composite. -/
def emb2 (u : M1.σ) (b : Option (M2.Γ M2.k₀)) (c : TM2.Cfg M2.Γ M2.Λ M2.σ) :
    TM2.Cfg (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2) :=
  ⟨c.l.map (fun l => Sum.inr (Sum.inl l)), (u, c.var, b), embStk2 c.stk⟩

theorem sim1 (w : M2.σ × Option (M2.Γ M2.k₀)) (q : TM2.Stmt M1.Γ M1.Λ M1.σ) (v : M1.σ)
    (S : ∀ k, List (M1.Γ k)) :
    TM2.stepAux (tr1 q) ((v, w) : Cσ M1 M2) (embStk1 S) = emb1 w (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    have := ih v (Function.update S k (f v :: S k))
    rw [embStk1_update] at this
    exact this
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
    have := ih (f v (S k).head?) (Function.update S k (S k).tail)
    rw [embStk1_update] at this
    exact this
  | load a q ih => exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [tr1, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => rfl
  | halt => rfl

theorem sim2 (u : M1.σ) (b : Option (M2.Γ M2.k₀)) (q : TM2.Stmt M2.Γ M2.Λ M2.σ) (v : M2.σ)
    (S : ∀ k, List (M2.Γ k)) :
    TM2.stepAux (tr2 q) ((u, v, b) : Cσ M1 M2) (embStk2 S) = emb2 u b (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    have := ih v (Function.update S k (f v :: S k))
    rw [embStk2_update] at this
    exact this
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
    have := ih (f v (S k).head?) (Function.update S k (S k).tail)
    rw [embStk2_update] at this
    exact this
  | load a q ih => exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [tr2, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => rfl
  | halt => rfl

variable (φ : M1.Γ M1.k₁ → M2.Γ M2.k₀) (d : Option (M2.Γ M2.k₀))

theorem step1 (w : M2.σ × Option (M2.Γ M2.k₀)) (c c' : TM2.Cfg M1.Γ M1.Λ M1.σ)
    (h : TM2.step M1.m c = some c') :
    TM2.step (prog M1 M2 φ d) (emb1 w c) = some (emb1 w c') := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => simp [TM2.step] at h
  | some l =>
    simp only [TM2.step, Option.some.injEq] at h
    subst h
    exact congrArg some (sim1 w (M1.m l) v S)

theorem step2 (u : M1.σ) (b : Option (M2.Γ M2.k₀)) (c c' : TM2.Cfg M2.Γ M2.Λ M2.σ)
    (h : TM2.step M2.m c = some c') :
    TM2.step (prog M1 M2 φ d) (emb2 u b c) = some (emb2 u b c') := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => simp [TM2.step] at h
  | some l =>
    simp only [TM2.step, Option.some.injEq] at h
    subst h
    exact congrArg some (sim2 u b (M2.m l) v S)

/-- The stacks during the transfer: output of `M1`, temporary, input of `M2`. -/
def st (l : List (M1.Γ M1.k₁)) (t u : List (M2.Γ M2.k₀)) : ∀ k, List (CΓ M1 M2 k) :=
  Function.update (Function.update (Function.update (fun _ => [])
    (some (Sum.inl M1.k₁)) l) none t) (some (Sum.inr M2.k₀)) u

theorem st_fst (l : List (M1.Γ M1.k₁)) (t u : List (M2.Γ M2.k₀)) :
    (st l t u : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inl M1.k₁)) = l := by
  unfold st
  rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp), Function.update_self]

theorem st_snd (l : List (M1.Γ M1.k₁)) (t u : List (M2.Γ M2.k₀)) :
    (st l t u : ∀ k, List (CΓ M1 M2 k)) none = t := by
  unfold st
  rw [Function.update_of_ne (by simp), Function.update_self]

theorem st_thd (l : List (M1.Γ M1.k₁)) (t u : List (M2.Γ M2.k₀)) :
    (st l t u : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inr M2.k₀)) = u := by
  unfold st
  rw [Function.update_self]

theorem st_set_fst (l l' : List (M1.Γ M1.k₁)) (t u : List (M2.Γ M2.k₀)) :
    Function.update (st l t u : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inl M1.k₁)) l' = st l' t u :=
  update3_fst _ (by simp) (by simp) _ _ _ _

theorem st_set_snd (l : List (M1.Γ M1.k₁)) (t t' u : List (M2.Γ M2.k₀)) :
    Function.update (st l t u : ∀ k, List (CΓ M1 M2 k)) none t' = st l t' u :=
  update3_snd _ (by simp) _ _ _ _

theorem st_set_thd (l : List (M1.Γ M1.k₁)) (t u u' : List (M2.Γ M2.k₀)) :
    Function.update (st l t u : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inr M2.k₀)) u' = st l t u' :=
  Function.update_idem _ _ _

theorem st_start (l : List (M1.Γ M1.k₁)) :
    (st l [] [] : ∀ k, List (CΓ M1 M2 k)) =
      Function.update (fun _ => [] : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inl M1.k₁)) l := by
  unfold st
  rw [Function.update_eq_self_iff.mpr, Function.update_eq_self_iff.mpr]
  · rw [Function.update_of_ne (by simp)]
  · rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp)]

theorem st_end (u : List (M2.Γ M2.k₀)) :
    (st [] [] u : ∀ k, List (CΓ M1 M2 k)) =
      Function.update (fun _ => [] : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inr M2.k₀)) u := by
  unfold st
  congr 1
  rw [Function.update_eq_self_iff.mpr, Function.update_eq_self_iff.mpr]
  · rfl
  · rw [Function.update_of_ne (by simp)]

end PEqualNP.Library.Machines
end


-- ==== PEqualNP.Library.Machines.ComposeRun
section

/-!
# The composite machine computes the composition in polynomial time

Helper module (proofs only, no statement may use it). The run of `comp M1 M2 φ d` is the run of
`M1`, then the two transfer loops, then the run of `M2`. The output of `M1` is no longer than the
input plus `maxPush M1` per step, which keeps the whole run polynomial.
-/

namespace PEqualNP.Library.Machines

open Turing

variable {M1 M2 : FinTM2} (φ : M1.Γ M1.k₁ → M2.Γ M2.k₀)

/-- Configurations of the composite. -/
abbrev CCfg (M1 M2 : FinTM2) : Type := TM2.Cfg (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)

theorem stepA_cons (dd : M2.Γ M2.k₀) (v1 : M1.σ) (v2 : M2.σ) (b : Option (M2.Γ M2.k₀))
    (x : M1.Γ M1.k₁) (l : List (M1.Γ M1.k₁)) (t u : List (M2.Γ M2.k₀)) :
    TM2.step (prog M1 M2 φ (some dd))
        (⟨some (Sum.inr (Sum.inr false)), (v1, v2, b), st (x :: l) t u⟩ : CCfg M1 M2) =
      some ⟨some (Sum.inr (Sum.inr false)), (v1, v2, some (φ x)), st l (φ x :: t) u⟩ := by
  simp only [TM2.step, prog, tA, TM2.stepAux]
  rw [st_fst]
  simp only [List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, Bool.cond_true,
    Option.getD_some]
  rw [st_set_fst, st_snd, st_set_snd]

theorem stepA_nil (dd : M2.Γ M2.k₀) (v1 : M1.σ) (v2 : M2.σ) (b : Option (M2.Γ M2.k₀))
    (t u : List (M2.Γ M2.k₀)) :
    TM2.step (prog M1 M2 φ (some dd))
        (⟨some (Sum.inr (Sum.inr false)), (v1, v2, b), st [] t u⟩ : CCfg M1 M2) =
      some ⟨some (Sum.inr (Sum.inr true)), (v1, v2, none), st [] t u⟩ := by
  simp only [TM2.step, prog, tA, TM2.stepAux]
  rw [st_fst]
  simp only [List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, Bool.cond_false]
  rw [st_set_fst]

theorem stepB_cons (dd : M2.Γ M2.k₀) (v1 : M1.σ) (v2 : M2.σ) (b : Option (M2.Γ M2.k₀))
    (x : M2.Γ M2.k₀) (t u : List (M2.Γ M2.k₀)) :
    TM2.step (prog M1 M2 φ (some dd))
        (⟨some (Sum.inr (Sum.inr true)), (v1, v2, b), st [] (x :: t) u⟩ : CCfg M1 M2) =
      some ⟨some (Sum.inr (Sum.inr true)), (v1, v2, some x), st [] t (x :: u)⟩ := by
  simp only [TM2.step, prog, tB, TM2.stepAux]
  rw [st_snd]
  simp only [List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some]
  rw [st_set_snd, st_thd, st_set_thd]

theorem stepB_nil (dd : M2.Γ M2.k₀) (v1 : M1.σ) (v2 : M2.σ) (b : Option (M2.Γ M2.k₀))
    (u : List (M2.Γ M2.k₀)) :
    TM2.step (prog M1 M2 φ (some dd))
        (⟨some (Sum.inr (Sum.inr true)), (v1, v2, b), st [] [] u⟩ : CCfg M1 M2) =
      some ⟨some (Sum.inr (Sum.inl M2.main)), (v1, v2, none), st [] [] u⟩ := by
  simp only [TM2.step, prog, tB, TM2.stepAux]
  rw [st_snd]
  simp only [List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false]
  rw [st_set_snd]

theorem loopA (dd : M2.Γ M2.k₀) (v1 : M1.σ) (v2 : M2.σ) (u : List (M2.Γ M2.k₀)) :
    ∀ (l : List (M1.Γ M1.k₁)) (t : List (M2.Γ M2.k₀)) (b : Option (M2.Γ M2.k₀)),
      (flip bind (TM2.step (prog M1 M2 φ (some dd))))^[l.length + 1]
          (some (⟨some (Sum.inr (Sum.inr false)), (v1, v2, b), st l t u⟩ : CCfg M1 M2)) =
        some ⟨some (Sum.inr (Sum.inr true)), (v1, v2, none), st [] ((l.map φ).reverse ++ t) u⟩ := by
  intro l
  induction l with
  | nil => intro t b; exact stepA_nil φ dd v1 v2 b t u
  | cons x l ih =>
    intro t b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (prog M1 M2 φ (some dd)))
        (some (⟨some (Sum.inr (Sum.inr false)), (v1, v2, b), st (x :: l) t u⟩ : CCfg M1 M2)) =
        some ⟨some (Sum.inr (Sum.inr false)), (v1, v2, some (φ x)), st l (φ x :: t) u⟩ :=
      stepA_cons φ dd v1 v2 b x l t u
    rw [e, ih]
    simp

theorem loopB (dd : M2.Γ M2.k₀) (v1 : M1.σ) (v2 : M2.σ) :
    ∀ (t u : List (M2.Γ M2.k₀)) (b : Option (M2.Γ M2.k₀)),
      (flip bind (TM2.step (prog M1 M2 φ (some dd))))^[t.length + 1]
          (some (⟨some (Sum.inr (Sum.inr true)), (v1, v2, b), st [] t u⟩ : CCfg M1 M2)) =
        some ⟨some (Sum.inr (Sum.inl M2.main)), (v1, v2, none), st [] [] (t.reverse ++ u)⟩ := by
  intro t
  induction t with
  | nil => intro u b; exact stepB_nil φ dd v1 v2 b u
  | cons x t ih =>
    intro u b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (prog M1 M2 φ (some dd)))
        (some (⟨some (Sum.inr (Sum.inr true)), (v1, v2, b), st [] (x :: t) u⟩ : CCfg M1 M2)) =
        some ⟨some (Sum.inr (Sum.inr true)), (v1, v2, some x), st [] t (x :: u)⟩ :=
      stepB_cons φ dd v1 v2 b x t u
    rw [e, ih]
    simp

/-- The transfer: from a halted `M1` to a fresh `M2`, in at most `2 * length + 2` steps. -/
theorem transfer (d : Option (M2.Γ M2.k₀)) (hd : d = none → IsEmpty (M2.Γ M2.k₀))
    (v1 : M1.σ) (v2 : M2.σ) (o : List (M1.Γ M1.k₁)) :
    ∃ n, n ≤ 2 * o.length + 2 ∧
      (flip bind (TM2.step (prog M1 M2 φ d)))^[n]
          (some (⟨some (Sum.inr (Sum.inr false)), (v1, v2, none),
            Function.update (fun _ => [] : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inl M1.k₁)) o⟩ :
            CCfg M1 M2)) =
        some ⟨some (Sum.inr (Sum.inl M2.main)), (v1, v2, none),
          Function.update (fun _ => [] : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inr M2.k₀))
            (o.map φ)⟩ := by
  cases d with
  | none =>
    have := hd rfl
    have ho : o = [] := by
      cases o with
      | nil => rfl
      | cons x _ => exact (IsEmpty.false (φ x)).elim
    subst ho
    refine ⟨1, by omega, ?_⟩
    show some _ = some _
    simp only [prog, tA, TM2.stepAux, List.map_nil]
    rw [Function.update_eq_self_iff.mpr rfl, Function.update_eq_self_iff.mpr rfl]
  | some dd =>
    refine ⟨((o.map φ).reverse ++ []).length + 1 + (o.length + 1), by simp; omega, ?_⟩
    rw [Function.iterate_add_apply, ← st_start, loopA, loopB, ← st_end]
    simp

theorem emb1_init (d : Option (M2.Γ M2.k₀)) (i : List (M1.Γ M1.k₀)) :
    emb1 (M2.initialState, none) (initList M1 i) = initList (comp M1 M2 φ d) i := by
  rw [initList_eq]
  refine Eq.trans ?_ (initList_eq (comp M1 M2 φ d) i).symm
  show (⟨_, _, embStk1 _⟩ : CCfg M1 M2) = _
  rw [embStk1_update, embStk1_nil]
  rfl

theorem emb1_halt (w : M2.σ × Option (M2.Γ M2.k₀)) (o : List (M1.Γ M1.k₁)) :
    emb1 w (haltList M1 o) =
      (⟨some (Sum.inr (Sum.inr false)), (M1.initialState, w),
        Function.update (fun _ => [] : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inl M1.k₁)) o⟩ :
        CCfg M1 M2) := by
  rw [haltList_eq]
  show (⟨_, _, embStk1 _⟩ : CCfg M1 M2) = _
  rw [embStk1_update, embStk1_nil]
  rfl

theorem emb2_init (u : M1.σ) (i : List (M2.Γ M2.k₀)) :
    emb2 u none (initList M2 i) =
      (⟨some (Sum.inr (Sum.inl M2.main)), (u, M2.initialState, none),
        Function.update (fun _ => [] : ∀ k, List (CΓ M1 M2 k)) (some (Sum.inr M2.k₀)) i⟩ :
        CCfg M1 M2) := by
  rw [initList_eq]
  show (⟨_, _, embStk2 _⟩ : CCfg M1 M2) = _
  rw [embStk2_update, embStk2_nil]
  rfl

theorem emb2_halt (d : Option (M2.Γ M2.k₀)) (o : List (M2.Γ M2.k₁)) :
    emb2 M1.initialState none (haltList M2 o) = haltList (comp M1 M2 φ d) o := by
  rw [haltList_eq]
  refine Eq.trans ?_ (haltList_eq (comp M1 M2 φ d) o).symm
  show (⟨_, _, embStk2 _⟩ : CCfg M1 M2) = _
  rw [embStk2_update, embStk2_nil]
  rfl

/-- The run of the composite, with its length. -/
theorem comp_run (d : Option (M2.Γ M2.k₀)) (hd : d = none → IsEmpty (M2.Γ M2.k₀))
    (i : List (M1.Γ M1.k₀)) (o1 : List (M1.Γ M1.k₁)) (o2 : List (M2.Γ M2.k₁)) (s1 s2 : ℕ)
    (h1 : (flip bind (TM2.step M1.m))^[s1] (some (initList M1 i)) = some (haltList M1 o1))
    (h2 : (flip bind (TM2.step M2.m))^[s2] (some (initList M2 (o1.map φ))) =
      some (haltList M2 o2)) :
    ∃ n, n ≤ s1 + (2 * o1.length + 2) + s2 ∧ o1.length ≤ i.length + maxPush M1 * s1 ∧
      (flip bind (TM2.step (prog M1 M2 φ d)))^[n] (some (initList (comp M1 M2 φ d) i)) =
        some (haltList (comp M1 M2 φ d) o2) := by
  have p1 := simulate (TM2.step M1.m) (TM2.step (prog M1 M2 φ d))
    (emb1 (M2.initialState, none)) (step1 φ d _) s1 _ _ h1
  rw [emb1_init φ d, emb1_halt] at p1
  obtain ⟨nt, hnt, pt⟩ := transfer φ d hd M1.initialState M2.initialState o1
  have p2 := simulate (TM2.step M2.m) (TM2.step (prog M1 M2 φ d))
    (emb2 M1.initialState none) (step2 φ d _ _) s2 _ _ h2
  rw [emb2_init, emb2_halt φ d] at p2
  refine ⟨s2 + (nt + s1), by omega, ?_, ?_⟩
  · have := run_length M1 M1.k₁ s1 _ _ h1
    rw [haltList_eq, initList_eq] at this
    simp only [Function.update_self] at this
    refine this.trans (Nat.add_le_add_right ?_ _)
    by_cases h : M1.k₁ = M1.k₀
    · rw [h, Function.update_self]
    · rw [Function.update_of_ne h]; simp
  · rw [Function.iterate_add_apply, Function.iterate_add_apply, p1, pt, p2]
    rfl

/-- Polynomial-time computable functions compose. -/
theorem comp_polyTime {α β γ αΓ βΓ γΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (ec : γ → List γΓ) (f : α → β) (g : β → γ) (c1 : TM2ComputableInPolyTime ea eb f)
    (c2 : TM2ComputableInPolyTime eb ec g) :
    Nonempty (TM2ComputableInPolyTime ea ec (fun a => g (f a))) := by
  classical
  let φ : c1.tm.Γ c1.tm.k₁ → c2.tm.Γ c2.tm.k₀ :=
    fun x => c2.inputAlphabet.invFun (c1.outputAlphabet x)
  let d : Option (c2.tm.Γ c2.tm.k₀) :=
    if h : Nonempty (c2.tm.Γ c2.tm.k₀) then some (Classical.choice h) else none
  have hd : d = none → IsEmpty (c2.tm.Γ c2.tm.k₀) := by
    intro h
    by_cases hn : Nonempty (c2.tm.Γ c2.tm.k₀)
    · simp [d, hn] at h
    · exact not_nonempty_iff.mp hn
  let T : Polynomial ℕ :=
    c1.time + (Polynomial.C 2 * (Polynomial.X + Polynomial.C (maxPush c1.tm) * c1.time) +
      Polynomial.C 2) +
      c2.time.comp (Polynomial.X + Polynomial.C (maxPush c1.tm) * c1.time)
  have key : ∀ a, ∃ n, n ≤ T.eval (ea a).length ∧
      (flip bind (TM2.step (prog c1.tm c2.tm φ d)))^[n]
          (some (initList (comp c1.tm c2.tm φ d) (List.map c1.inputAlphabet.invFun (ea a)))) =
        some (haltList (comp c1.tm c2.tm φ d)
          (List.map c2.outputAlphabet.invFun (ec (g (f a))))) := by
    intro a
    have r1 := c1.outputsFun a
    have r2 := c2.outputsFun (f a)
    have hφ : (List.map c1.outputAlphabet.invFun (eb (f a))).map φ =
        List.map c2.inputAlphabet.invFun (eb (f a)) := by
      rw [List.map_map]
      refine List.map_congr_left fun y _ => ?_
      show c2.inputAlphabet.invFun (c1.outputAlphabet (c1.outputAlphabet.invFun y)) = _
      exact congrArg _ (c1.outputAlphabet.right_inv y)
    have h2 : (flip bind (TM2.step c2.tm.m))^[r2.steps]
        (some (initList c2.tm ((List.map c1.outputAlphabet.invFun (eb (f a))).map φ))) =
        some (haltList c2.tm (List.map c2.outputAlphabet.invFun (ec (g (f a))))) := by
      rw [hφ]; exact r2.evals_in_steps
    obtain ⟨n, hn, hlen, hrun⟩ := comp_run φ d hd _ _ _ r1.steps r2.steps r1.evals_in_steps h2
    refine ⟨n, hn.trans ?_, hrun⟩
    have b1 := r1.steps_le_m
    have b2 := r2.steps_le_m
    simp only [List.length_map] at hlen
    have hmul : maxPush c1.tm * r1.steps ≤
        maxPush c1.tm * Polynomial.eval (ea a).length c1.time := Nat.mul_le_mul_left _ b1
    have b3 : Polynomial.eval (eb (f a)).length c2.time ≤
        Polynomial.eval ((ea a).length + maxPush c1.tm * Polynomial.eval (ea a).length c1.time)
          c2.time := eval_mono _ (by omega)
    simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_comp, List.length_map]
    omega
  exact ⟨{
    tm := comp c1.tm c2.tm φ d
    inputAlphabet := c1.inputAlphabet
    outputAlphabet := c2.outputAlphabet
    time := T
    outputsFun := fun a =>
      ⟨⟨Classical.choose (key a), (Classical.choose_spec (key a)).2⟩,
        (Classical.choose_spec (key a)).1⟩ }⟩

end PEqualNP.Library.Machines
end


-- ==== PEqualNP.TMC.Pipeline
section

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
end


-- ==== PEqualNP.Library.Machines.FilterMap
section

/-!
# A machine that maps and filters its input symbol by symbol

Helper module (proofs only, no statement may use it).

For `φ : Γ₀ → Option Γ₁` the machine `fm φ d` turns the input `l` into `l.filterMap φ`. It moves
the input onto a temporary stack (which reverses it), then moves the temporary stack to the
output, writing `φ x` for each symbol `x` when it is defined. It takes `2 * length + 2` steps.

Used for: negating an answer bit, and the first component of a pair.

A push needs a total function from the internal state to the symbol pushed, so the machine takes
a default output symbol `d` that is never actually written. With no output symbol at all
(`d = none`) nothing is ever written.
-/

namespace PEqualNP.Library.Machines

open Turing

variable {Γ₀ Γ₁ : Type}

/-- Stack alphabets: input (`some false`), temporary (`none`), output (`some true`). -/
@[reducible] def FΓ (Γ₀ Γ₁ : Type) : Option Bool → Type
  | some false => Γ₀
  | none => Option Γ₀
  | some true => Γ₁

/-- The program: label `false` empties the input, label `true` writes the output. -/
def fmProg (φ : Γ₀ → Option Γ₁) (d : Option Γ₁) : Bool → TM2.Stmt (FΓ Γ₀ Γ₁) Bool (Option Γ₀)
  | false =>
    .pop (some false) (fun _ o => o)
      (.branch (fun s => s.isSome)
        (.push none (fun s => s) (.goto fun _ => false))
        (.goto fun _ => true))
  | true =>
    .pop none (fun _ o => o.join)
      (.branch (fun s => s.isSome)
        (.branch (fun s => (s.bind φ).isSome)
          (match d with
            | some dd => .push (some true) (fun s => (s.bind φ).getD dd) (.goto fun _ => true)
            | none => .goto fun _ => true)
          (.goto fun _ => true))
        .halt)

/-- The machine. -/
def fm [Fintype Γ₀] (φ : Γ₀ → Option Γ₁) (d : Option Γ₁) : FinTM2 where
  K := Option Bool
  k₀ := some false
  k₁ := some true
  Γ := FΓ Γ₀ Γ₁
  Λ := Bool
  main := false
  σ := Option Γ₀
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Γ₀)
  m := fmProg φ d

/-- The stacks: input, temporary, output. -/
def fst3 (l : List Γ₀) (t : List (Option Γ₀)) (u : List Γ₁) : ∀ k, List (FΓ Γ₀ Γ₁ k) :=
  Function.update (Function.update (Function.update (fun _ => [])
    (some false) l) none t) (some true) u

theorem fst3_fst (l : List Γ₀) (t : List (Option Γ₀)) (u : List Γ₁) :
    fst3 l t u (some false) = l := by
  unfold fst3
  rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp), Function.update_self]

theorem fst3_snd (l : List Γ₀) (t : List (Option Γ₀)) (u : List Γ₁) :
    fst3 l t u none = t := by
  unfold fst3
  rw [Function.update_of_ne (by simp), Function.update_self]

theorem fst3_thd (l : List Γ₀) (t : List (Option Γ₀)) (u : List Γ₁) :
    fst3 l t u (some true) = u := by
  unfold fst3
  rw [Function.update_self]

theorem fst3_set_fst (l l' : List Γ₀) (t : List (Option Γ₀)) (u : List Γ₁) :
    Function.update (fst3 l t u) (some false) l' = fst3 l' t u :=
  update3_fst _ (by simp) (by simp) _ _ _ _

theorem fst3_set_snd (l : List Γ₀) (t t' : List (Option Γ₀)) (u : List Γ₁) :
    Function.update (fst3 l t u) none t' = fst3 l t' u :=
  update3_snd _ (by simp) _ _ _ _

theorem fst3_set_thd (l : List Γ₀) (t : List (Option Γ₀)) (u u' : List Γ₁) :
    Function.update (fst3 l t u) (some true) u' = fst3 l t u' :=
  Function.update_idem _ _ _

theorem fst3_start (l : List Γ₀) :
    (fst3 l [] [] : ∀ k, List (FΓ Γ₀ Γ₁ k)) =
      Function.update (fun _ => [] : ∀ k, List (FΓ Γ₀ Γ₁ k)) (some false) l := by
  unfold fst3
  rw [Function.update_eq_self_iff.mpr, Function.update_eq_self_iff.mpr]
  · rw [Function.update_of_ne (by simp)]
  · rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp)]

theorem fst3_end (u : List Γ₁) :
    (fst3 [] [] u : ∀ k, List (FΓ Γ₀ Γ₁ k)) =
      Function.update (fun _ => [] : ∀ k, List (FΓ Γ₀ Γ₁ k)) (some true) u := by
  unfold fst3
  congr 1
  rw [Function.update_eq_self_iff.mpr, Function.update_eq_self_iff.mpr]
  · rfl
  · rw [Function.update_of_ne (by simp)]

/-- Configurations of the machine. -/
abbrev FCfg (Γ₀ Γ₁ : Type) : Type := TM2.Cfg (FΓ Γ₀ Γ₁) Bool (Option Γ₀)

variable (φ : Γ₀ → Option Γ₁) (d : Option Γ₁)

theorem fmA_cons (b : Option Γ₀) (x : Γ₀) (l : List Γ₀) (t : List (Option Γ₀)) (u : List Γ₁) :
    TM2.step (fmProg φ d) (⟨some false, b, fst3 (x :: l) t u⟩ : FCfg Γ₀ Γ₁) =
      some ⟨some false, some x, fst3 l (some x :: t) u⟩ := by
  simp only [TM2.step, fmProg, TM2.stepAux]
  rw [fst3_fst]
  simp only [List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true]
  rw [fst3_set_fst, fst3_snd, fst3_set_snd]

theorem fmA_nil (b : Option Γ₀) (t : List (Option Γ₀)) (u : List Γ₁) :
    TM2.step (fmProg φ d) (⟨some false, b, fst3 [] t u⟩ : FCfg Γ₀ Γ₁) =
      some ⟨some true, none, fst3 [] t u⟩ := by
  simp only [TM2.step, fmProg, TM2.stepAux]
  rw [fst3_fst]
  simp only [List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false]
  rw [fst3_set_fst]

theorem fmB_cons (hd : d = none → ∀ x, φ x = none) (b : Option Γ₀) (x : Γ₀)
    (t : List (Option Γ₀)) (u : List Γ₁) :
    TM2.step (fmProg φ d) (⟨some true, b, fst3 [] (some x :: t) u⟩ : FCfg Γ₀ Γ₁) =
      some ⟨some true, some x, fst3 [] t ((φ x).toList ++ u)⟩ := by
  simp only [TM2.step, fmProg, TM2.stepAux]
  rw [fst3_snd]
  simp only [List.head?_cons, List.tail_cons, Option.join_some, Option.isSome_some,
    Bool.cond_true, Option.bind_some]
  rw [fst3_set_snd]
  cases hφ : φ x with
  | none => simp
  | some y =>
    cases d with
    | none => rw [hd rfl x] at hφ; exact absurd hφ (by simp)
    | some dd =>
      simp only [Option.isSome_some, Bool.cond_true, TM2.stepAux,
        Option.toList_some, List.singleton_append]
      rw [fst3_thd, fst3_set_thd]
      simp [hφ]

theorem fmB_nil (b : Option Γ₀) (u : List Γ₁) :
    TM2.step (fmProg φ d) (⟨some true, b, fst3 [] [] u⟩ : FCfg Γ₀ Γ₁) =
      some ⟨none, none, fst3 [] [] u⟩ := by
  simp only [TM2.step, fmProg, TM2.stepAux]
  rw [fst3_snd]
  simp only [List.head?_nil, List.tail_nil, Option.join_none, Option.isSome_none,
    Bool.cond_false]
  rw [fst3_set_snd]

theorem fmLoopA (u : List Γ₁) :
    ∀ (l : List Γ₀) (t : List (Option Γ₀)) (b : Option Γ₀),
      (flip bind (TM2.step (fmProg φ d)))^[l.length + 1]
          (some (⟨some false, b, fst3 l t u⟩ : FCfg Γ₀ Γ₁)) =
        some ⟨some true, none, fst3 [] (l.reverse.map some ++ t) u⟩ := by
  intro l
  induction l with
  | nil => intro t b; exact fmA_nil φ d b t u
  | cons x l ih =>
    intro t b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (fmProg φ d))
        (some (⟨some false, b, fst3 (x :: l) t u⟩ : FCfg Γ₀ Γ₁)) =
        some ⟨some false, some x, fst3 l (some x :: t) u⟩ := fmA_cons φ d b x l t u
    rw [e, ih]
    simp

theorem fmLoopB (hd : d = none → ∀ x, φ x = none) :
    ∀ (t : List Γ₀) (u : List Γ₁) (b : Option Γ₀),
      (flip bind (TM2.step (fmProg φ d)))^[t.length + 1]
          (some (⟨some true, b, fst3 [] (t.map some) u⟩ : FCfg Γ₀ Γ₁)) =
        some ⟨none, none, fst3 [] [] ((t.filterMap φ).reverse ++ u)⟩ := by
  intro t
  induction t with
  | nil => intro u b; exact fmB_nil φ d b u
  | cons x t ih =>
    intro u b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (fmProg φ d))
        (some (⟨some true, b, fst3 [] ((x :: t).map some) u⟩ : FCfg Γ₀ Γ₁)) =
        some ⟨some true, some x, fst3 [] (t.map some) ((φ x).toList ++ u)⟩ :=
      fmB_cons φ d hd b x (t.map some) u
    rw [e, ih]
    cases hφ : φ x <;> simp [hφ]

theorem fm_run [Fintype Γ₀] (hd : d = none → ∀ x, φ x = none) (l : List Γ₀) :
    (flip bind (TM2.step (fmProg φ d)))^[l.length + 1 + (l.length + 1)]
        (some (initList (fm φ d) l)) = some (haltList (fm φ d) (l.filterMap φ)) := by
  refine (congrArg (fun c => (flip bind (TM2.step (fmProg φ d)))^[l.length + 1 + (l.length + 1)]
    (some c)) (initList_eq (fm φ d) l)).trans
    (Eq.trans ?_ (congrArg some (haltList_eq (fm φ d) (l.filterMap φ))).symm)
  show (flip bind (TM2.step (fmProg φ d)))^[l.length + 1 + (l.length + 1)]
    (some (⟨some false, none, Function.update (fun _ => []) (some false) l⟩ : FCfg Γ₀ Γ₁)) =
    some (⟨none, none, Function.update (fun _ => []) (some true) (l.filterMap φ)⟩ : FCfg Γ₀ Γ₁)
  rw [Function.iterate_add_apply, ← fst3_start, fmLoopA, ← fst3_end]
  have := fmLoopB φ d hd l.reverse [] none
  rw [List.length_reverse] at this
  simpa [List.filterMap_reverse] using this

/-- A function whose encoded output is the encoded input mapped and filtered symbol by symbol is
computable in linear time. -/
theorem filterMap_polyTime {α β αΓ βΓ : Type} [Fintype αΓ] (ea : α → List αΓ)
    (eb : β → List βΓ) (f : α → β) (φ : αΓ → Option βΓ)
    (h : ∀ a, eb (f a) = (ea a).filterMap φ) :
    Nonempty (TM2ComputableInPolyTime ea eb f) := by
  classical
  let d : Option βΓ := if h : Nonempty βΓ then some (Classical.choice h) else none
  have hd : d = none → ∀ x, φ x = none := by
    intro hdn x
    by_cases hn : Nonempty βΓ
    · simp [d, hn] at hdn
    · cases hφ : φ x with
      | none => rfl
      | some y => exact absurd ⟨y⟩ hn
  exact ⟨{
    tm := fm φ d
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
    outputsFun := fun a =>
      { steps := (ea a).length + 1 + ((ea a).length + 1)
        evals_in_steps := by
          have hm : ∀ (γ : Type) (l : List γ), List.map (Equiv.refl γ).invFun l = l :=
            fun γ l => by simp
          have := fm_run φ d hd (ea a)
          exact (congrArg (fun l => (flip bind (TM2.step (fmProg φ d)))^[(ea a).length + 1 +
            ((ea a).length + 1)] (some (initList (fm φ d) l))) (hm αΓ (ea a))).trans
            (this.trans (congrArg (fun l => some (haltList (fm φ d) l)) ((h a).symm.trans (hm βΓ (eb (f a))).symm)))
        steps_le_m := by
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]
          omega } }⟩

end PEqualNP.Library.Machines
end


-- ==== PEqualNP.Library.Machines.TwoPass
section

/-!
# A machine that reads its input twice, mapping and filtering it symbol by symbol

Helper module (proofs only, no statement may use it).

For `φ₁ φ₂ : Γ₀ → Option Γ₁` the machine `tp φ₁ φ₂ d` turns the input `l` into
`l.filterMap φ₁ ++ l.filterMap φ₂`. It has five stacks: input, three temporary stacks, output.

* Loop `a` moves the input onto the first temporary stack (which reverses it).
* Loop `b` moves the first temporary stack onto the second one, writing `φ₂ x` on the output for
  each symbol `x` when it is defined. The second temporary stack is again in the original order.
* Loop `c` moves the second temporary stack onto the third one (reversed again).
* Loop `e` empties the third temporary stack, writing `φ₁ x` on the output when it is defined.

It takes `4 * length + 4` steps.

Used for: duplicating a string into a pair, and swapping the components of a pair.

A push needs a total function from the internal state to the symbol pushed, so the machine takes
a default output symbol `d` that is never actually written. With no output symbol at all
(`d = none`) nothing is ever written.
-/

namespace PEqualNP.Library.Machines

open Turing

/-- The five stacks: input, three temporary stacks, output. -/
inductive TPK : Type
  | inp | t1 | t2 | t3 | out
  deriving DecidableEq

instance : Fintype TPK :=
  Fintype.ofList [.inp, .t1, .t2, .t3, .out] (fun x => by cases x <;> simp)

/-- The four loops. -/
inductive TPL : Type
  | a | b | c | e
  deriving DecidableEq

instance : Fintype TPL :=
  Fintype.ofList [.a, .b, .c, .e] (fun x => by cases x <;> simp)

variable {Γ₀ Γ₁ : Type}

/-- Stack alphabets. -/
@[reducible] def TPΓ (Γ₀ Γ₁ : Type) : TPK → Type
  | .inp => Γ₀
  | .t1 => Option Γ₀
  | .t2 => Option Γ₀
  | .t3 => Option Γ₀
  | .out => Γ₁

/-- Write `φ s` on the output when it is defined, then go to `lbl`. -/
def tpWrite (φ : Γ₀ → Option Γ₁) (d : Option Γ₁) (lbl : TPL) :
    TM2.Stmt (TPΓ Γ₀ Γ₁) TPL (Option Γ₀) :=
  .branch (fun s => (s.bind φ).isSome)
    (match d with
      | some dd => .push .out (fun s => (s.bind φ).getD dd) (.goto fun _ => lbl)
      | none => .goto fun _ => lbl)
    (.goto fun _ => lbl)

/-- The program. -/
def tpProg (φ₁ φ₂ : Γ₀ → Option Γ₁) (d : Option Γ₁) :
    TPL → TM2.Stmt (TPΓ Γ₀ Γ₁) TPL (Option Γ₀)
  | .a =>
    .pop .inp (fun _ o => o)
      (.branch (fun s => s.isSome)
        (.push .t1 (fun s => s) (.goto fun _ => .a))
        (.goto fun _ => .b))
  | .b =>
    .pop .t1 (fun _ o => o.join)
      (.branch (fun s => s.isSome)
        (.push .t2 (fun s => s) (tpWrite φ₂ d .b))
        (.goto fun _ => .c))
  | .c =>
    .pop .t2 (fun _ o => o.join)
      (.branch (fun s => s.isSome)
        (.push .t3 (fun s => s) (.goto fun _ => .c))
        (.goto fun _ => .e))
  | .e =>
    .pop .t3 (fun _ o => o.join)
      (.branch (fun s => s.isSome)
        (tpWrite φ₁ d .e)
        .halt)

/-- The machine. -/
def tp [Fintype Γ₀] (φ₁ φ₂ : Γ₀ → Option Γ₁) (d : Option Γ₁) : FinTM2 where
  K := TPK
  k₀ := .inp
  k₁ := .out
  Γ := TPΓ Γ₀ Γ₁
  Λ := TPL
  main := .a
  σ := Option Γ₀
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Γ₀)
  m := tpProg φ₁ φ₂ d

/-- The stacks. -/
def st5 (l : List Γ₀) (a b c : List (Option Γ₀)) (u : List Γ₁) : ∀ k, List (TPΓ Γ₀ Γ₁ k)
  | .inp => l
  | .t1 => a
  | .t2 => b
  | .t3 => c
  | .out => u

theorem st5_set_inp (l l' : List Γ₀) (a b c : List (Option Γ₀)) (u : List Γ₁) :
    Function.update (st5 l a b c u) .inp l' = st5 l' a b c u := by
  funext k; cases k <;> simp [st5]

theorem st5_set_t1 (l : List Γ₀) (a a' b c : List (Option Γ₀)) (u : List Γ₁) :
    Function.update (st5 l a b c u) .t1 a' = st5 l a' b c u := by
  funext k; cases k <;> simp [st5]

theorem st5_set_t2 (l : List Γ₀) (a b b' c : List (Option Γ₀)) (u : List Γ₁) :
    Function.update (st5 l a b c u) .t2 b' = st5 l a b' c u := by
  funext k; cases k <;> simp [st5]

theorem st5_set_t3 (l : List Γ₀) (a b c c' : List (Option Γ₀)) (u : List Γ₁) :
    Function.update (st5 l a b c u) .t3 c' = st5 l a b c' u := by
  funext k; cases k <;> simp [st5]

theorem st5_set_out (l : List Γ₀) (a b c : List (Option Γ₀)) (u u' : List Γ₁) :
    Function.update (st5 l a b c u) .out u' = st5 l a b c u' := by
  funext k; cases k <;> simp [st5]

theorem st5_start (l : List Γ₀) :
    (st5 l [] [] [] [] : ∀ k, List (TPΓ Γ₀ Γ₁ k)) =
      Function.update (fun _ => [] : ∀ k, List (TPΓ Γ₀ Γ₁ k)) .inp l := by
  funext k; cases k <;> simp [st5]

theorem st5_end (u : List Γ₁) :
    (st5 [] [] [] [] u : ∀ k, List (TPΓ Γ₀ Γ₁ k)) =
      Function.update (fun _ => [] : ∀ k, List (TPΓ Γ₀ Γ₁ k)) .out u := by
  funext k; cases k <;> simp [st5]

/-- Configurations of the machine. -/
abbrev TPCfg (Γ₀ Γ₁ : Type) : Type := TM2.Cfg (TPΓ Γ₀ Γ₁) TPL (Option Γ₀)

variable (φ₁ φ₂ : Γ₀ → Option Γ₁) (d : Option Γ₁)

theorem tpA_cons (s : Option Γ₀) (x : Γ₀) (l : List Γ₀) (a b c : List (Option Γ₀))
    (u : List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .a, s, st5 (x :: l) a b c u⟩ : TPCfg Γ₀ Γ₁) =
      some ⟨some .a, some x, st5 l (some x :: a) b c u⟩ := by
  simp [TM2.step, tpProg, TM2.stepAux, st5, st5_set_inp, st5_set_t1]

theorem tpA_nil (s : Option Γ₀) (a b c : List (Option Γ₀)) (u : List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .a, s, st5 [] a b c u⟩ : TPCfg Γ₀ Γ₁) =
      some ⟨some .b, none, st5 [] a b c u⟩ := by
  simp [TM2.step, tpProg, TM2.stepAux, st5, st5_set_inp]

theorem tpB_cons (hd : d = none → ∀ x, φ₂ x = none) (s : Option Γ₀) (x : Γ₀)
    (a b c : List (Option Γ₀)) (u : List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .b, s, st5 [] (some x :: a) b c u⟩ : TPCfg Γ₀ Γ₁) =
      some ⟨some .b, some x, st5 [] a (some x :: b) c ((φ₂ x).toList ++ u)⟩ := by
  cases hφ : φ₂ x with
  | none =>
    cases d <;>
      simp [TM2.step, tpProg, tpWrite, TM2.stepAux, st5, st5_set_t1, st5_set_t2, hφ]
  | some y =>
    cases d with
    | none => rw [hd rfl x] at hφ; exact absurd hφ (by simp)
    | some dd =>
      simp [TM2.step, tpProg, tpWrite, TM2.stepAux, st5, st5_set_t1, st5_set_t2,
        st5_set_out, hφ]

theorem tpB_nil (s : Option Γ₀) (b c : List (Option Γ₀)) (u : List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .b, s, st5 [] [] b c u⟩ : TPCfg Γ₀ Γ₁) =
      some ⟨some .c, none, st5 [] [] b c u⟩ := by
  simp [TM2.step, tpProg, TM2.stepAux, st5, st5_set_t1]

theorem tpC_cons (s : Option Γ₀) (x : Γ₀) (b c : List (Option Γ₀)) (u : List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .c, s, st5 [] [] (some x :: b) c u⟩ : TPCfg Γ₀ Γ₁) =
      some ⟨some .c, some x, st5 [] [] b (some x :: c) u⟩ := by
  simp [TM2.step, tpProg, TM2.stepAux, st5, st5_set_t2, st5_set_t3]

theorem tpC_nil (s : Option Γ₀) (c : List (Option Γ₀)) (u : List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .c, s, st5 [] [] [] c u⟩ : TPCfg Γ₀ Γ₁) =
      some ⟨some .e, none, st5 [] [] [] c u⟩ := by
  simp [TM2.step, tpProg, TM2.stepAux, st5, st5_set_t2]

theorem tpE_cons (hd : d = none → ∀ x, φ₁ x = none) (s : Option Γ₀) (x : Γ₀)
    (c : List (Option Γ₀)) (u : List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .e, s, st5 [] [] [] (some x :: c) u⟩ : TPCfg Γ₀ Γ₁) =
      some ⟨some .e, some x, st5 [] [] [] c ((φ₁ x).toList ++ u)⟩ := by
  cases hφ : φ₁ x with
  | none =>
    cases d <;>
      simp [TM2.step, tpProg, tpWrite, TM2.stepAux, st5, st5_set_t3, hφ]
  | some y =>
    cases d with
    | none => rw [hd rfl x] at hφ; exact absurd hφ (by simp)
    | some dd =>
      simp [TM2.step, tpProg, tpWrite, TM2.stepAux, st5, st5_set_t3, st5_set_out, hφ]

theorem tpE_nil (s : Option Γ₀) (u : List Γ₁) :
    TM2.step (tpProg φ₁ φ₂ d) (⟨some .e, s, st5 [] [] [] [] u⟩ : TPCfg Γ₀ Γ₁) =
      some ⟨none, none, st5 [] [] [] [] u⟩ := by
  simp [TM2.step, tpProg, TM2.stepAux, st5, st5_set_t3]

theorem tpLoopA (b c : List (Option Γ₀)) (u : List Γ₁) :
    ∀ (l : List Γ₀) (a : List (Option Γ₀)) (s : Option Γ₀),
      (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length + 1]
          (some (⟨some .a, s, st5 l a b c u⟩ : TPCfg Γ₀ Γ₁)) =
        some ⟨some .b, none, st5 [] (l.reverse.map some ++ a) b c u⟩ := by
  intro l
  induction l with
  | nil => intro a s; exact tpA_nil φ₁ φ₂ d s a b c u
  | cons x l ih =>
    intro a s
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (tpProg φ₁ φ₂ d))
        (some (⟨some .a, s, st5 (x :: l) a b c u⟩ : TPCfg Γ₀ Γ₁)) =
        some ⟨some .a, some x, st5 l (some x :: a) b c u⟩ := tpA_cons φ₁ φ₂ d s x l a b c u
    rw [e, ih]
    simp

theorem tpLoopB (hd : d = none → ∀ x, φ₂ x = none) (c : List (Option Γ₀)) :
    ∀ (t : List Γ₀) (b : List (Option Γ₀)) (u : List Γ₁) (s : Option Γ₀),
      (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[t.length + 1]
          (some (⟨some .b, s, st5 [] (t.map some) b c u⟩ : TPCfg Γ₀ Γ₁)) =
        some ⟨some .c, none,
          st5 [] [] (t.reverse.map some ++ b) c ((t.filterMap φ₂).reverse ++ u)⟩ := by
  intro t
  induction t with
  | nil => intro b u s; exact tpB_nil φ₁ φ₂ d s b c u
  | cons x t ih =>
    intro b u s
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (tpProg φ₁ φ₂ d))
        (some (⟨some .b, s, st5 [] ((x :: t).map some) b c u⟩ : TPCfg Γ₀ Γ₁)) =
        some ⟨some .b, some x, st5 [] (t.map some) (some x :: b) c ((φ₂ x).toList ++ u)⟩ :=
      tpB_cons φ₁ φ₂ d hd s x (t.map some) b c u
    rw [e, ih]
    cases hφ : φ₂ x <;> simp [hφ]

theorem tpLoopC (u : List Γ₁) :
    ∀ (t : List Γ₀) (c : List (Option Γ₀)) (s : Option Γ₀),
      (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[t.length + 1]
          (some (⟨some .c, s, st5 [] [] (t.map some) c u⟩ : TPCfg Γ₀ Γ₁)) =
        some ⟨some .e, none, st5 [] [] [] (t.reverse.map some ++ c) u⟩ := by
  intro t
  induction t with
  | nil => intro c s; exact tpC_nil φ₁ φ₂ d s c u
  | cons x t ih =>
    intro c s
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (tpProg φ₁ φ₂ d))
        (some (⟨some .c, s, st5 [] [] ((x :: t).map some) c u⟩ : TPCfg Γ₀ Γ₁)) =
        some ⟨some .c, some x, st5 [] [] (t.map some) (some x :: c) u⟩ :=
      tpC_cons φ₁ φ₂ d s x (t.map some) c u
    rw [e, ih]
    simp

theorem tpLoopE (hd : d = none → ∀ x, φ₁ x = none) :
    ∀ (t : List Γ₀) (u : List Γ₁) (s : Option Γ₀),
      (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[t.length + 1]
          (some (⟨some .e, s, st5 [] [] [] (t.map some) u⟩ : TPCfg Γ₀ Γ₁)) =
        some ⟨none, none, st5 [] [] [] [] ((t.filterMap φ₁).reverse ++ u)⟩ := by
  intro t
  induction t with
  | nil => intro u s; exact tpE_nil φ₁ φ₂ d s u
  | cons x t ih =>
    intro u s
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (tpProg φ₁ φ₂ d))
        (some (⟨some .e, s, st5 [] [] [] ((x :: t).map some) u⟩ : TPCfg Γ₀ Γ₁)) =
        some ⟨some .e, some x, st5 [] [] [] (t.map some) ((φ₁ x).toList ++ u)⟩ :=
      tpE_cons φ₁ φ₂ d hd s x (t.map some) u
    rw [e, ih]
    cases hφ : φ₁ x <;> simp [hφ]

theorem tp_run [Fintype Γ₀] (hd₁ : d = none → ∀ x, φ₁ x = none)
    (hd₂ : d = none → ∀ x, φ₂ x = none) (l : List Γ₀) :
    (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length + 1 + (l.length + 1) + (l.length + 1) +
        (l.length + 1)]
        (some (initList (tp φ₁ φ₂ d) l)) =
      some (haltList (tp φ₁ φ₂ d) (l.filterMap φ₁ ++ l.filterMap φ₂)) := by
  refine (congrArg (fun c => (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length + 1 +
    (l.length + 1) + (l.length + 1) + (l.length + 1)]
    (some c)) (initList_eq (tp φ₁ φ₂ d) l)).trans
    (Eq.trans ?_ (congrArg some
      (haltList_eq (tp φ₁ φ₂ d) (l.filterMap φ₁ ++ l.filterMap φ₂))).symm)
  show (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length + 1 + (l.length + 1) + (l.length + 1) +
      (l.length + 1)]
    (some (⟨some .a, none, Function.update (fun _ => []) .inp l⟩ : TPCfg Γ₀ Γ₁)) =
    some (⟨none, none, Function.update (fun _ => []) .out
      (l.filterMap φ₁ ++ l.filterMap φ₂)⟩ : TPCfg Γ₀ Γ₁)
  have hA : (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length + 1]
      (some (⟨some .a, none, st5 l [] [] [] []⟩ : TPCfg Γ₀ Γ₁)) =
      some ⟨some .b, none, st5 [] (l.reverse.map some) [] [] []⟩ := by
    simpa using tpLoopA φ₁ φ₂ d [] [] [] l [] none
  have hB : (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length + 1]
      (some (⟨some .b, none, st5 [] (l.reverse.map some) [] [] []⟩ : TPCfg Γ₀ Γ₁)) =
      some ⟨some .c, none, st5 [] [] (l.map some) [] (l.filterMap φ₂)⟩ := by
    have := tpLoopB φ₁ φ₂ d hd₂ [] l.reverse [] [] none
    rw [List.length_reverse] at this
    simpa [List.filterMap_reverse] using this
  have hC : (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length + 1]
      (some (⟨some .c, none, st5 [] [] (l.map some) [] (l.filterMap φ₂)⟩ : TPCfg Γ₀ Γ₁)) =
      some ⟨some .e, none, st5 [] [] [] (l.reverse.map some) (l.filterMap φ₂)⟩ := by
    simpa using tpLoopC φ₁ φ₂ d (l.filterMap φ₂) l [] none
  have hE : (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[l.length + 1]
      (some (⟨some .e, none, st5 [] [] [] (l.reverse.map some) (l.filterMap φ₂)⟩ :
        TPCfg Γ₀ Γ₁)) =
      some ⟨none, none, st5 [] [] [] [] (l.filterMap φ₁ ++ l.filterMap φ₂)⟩ := by
    have := tpLoopE φ₁ φ₂ d hd₁ l.reverse (l.filterMap φ₂) none
    rw [List.length_reverse] at this
    simpa [List.filterMap_reverse] using this
  rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
    ← st5_start, hA, hB, hC, hE, st5_end]

/-- A function whose encoded output is the encoded input mapped and filtered symbol by symbol
twice, the two results one after the other, is computable in linear time. -/
theorem twoPass_polyTime {α β αΓ βΓ : Type} [Fintype αΓ] (ea : α → List αΓ)
    (eb : β → List βΓ) (f : α → β) (φ₁ φ₂ : αΓ → Option βΓ)
    (h : ∀ a, eb (f a) = (ea a).filterMap φ₁ ++ (ea a).filterMap φ₂) :
    Nonempty (Turing.TM2ComputableInPolyTime ea eb f) := by
  classical
  let d : Option βΓ := if h : Nonempty βΓ then some (Classical.choice h) else none
  have hd : ∀ φ : αΓ → Option βΓ, d = none → ∀ x, φ x = none := by
    intro φ hdn x
    by_cases hn : Nonempty βΓ
    · simp [d, hn] at hdn
    · cases hφ : φ x with
      | none => rfl
      | some y => exact absurd ⟨y⟩ hn
  exact ⟨{
    tm := tp φ₁ φ₂ d
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := Polynomial.C 4 * Polynomial.X + Polynomial.C 4
    outputsFun := fun a =>
      { steps := (ea a).length + 1 + ((ea a).length + 1) + ((ea a).length + 1) +
          ((ea a).length + 1)
        evals_in_steps := by
          have hm : ∀ (γ : Type) (l : List γ), List.map (Equiv.refl γ).invFun l = l :=
            fun γ l => by simp
          have := tp_run φ₁ φ₂ d (hd φ₁) (hd φ₂) (ea a)
          exact (congrArg (fun l => (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[(ea a).length + 1 +
            ((ea a).length + 1) + ((ea a).length + 1) + ((ea a).length + 1)]
            (some (initList (tp φ₁ φ₂ d) l))) (hm αΓ (ea a))).trans
            (this.trans (congrArg (fun l => some (haltList (tp φ₁ φ₂ d) l))
              ((h a).symm.trans (hm βΓ (eb (f a))).symm)))
        steps_le_m := by
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]
          omega } }⟩

end PEqualNP.Library.Machines
end


-- ==== PEqualNP.Library.Machines.First
section

/-!
# Running a machine on the first component of a pair

Helper module (proofs only, no statement may use it).

For a machine `M` computing `f` on binary strings, `firstM M e₀ e₁` computes
`(x, w) ↦ (f x, w)` on the pair encoding. It has the stacks of `M` and four more: the input `I`,
a store `W` for the second component, a temporary stack `T` and the output `O`.

1. `l1`: empty `I`; first components go to `T`, second components to `W` (both reversed).
2. `l2`: move `T` to the input stack of `M` (order restored).
3. run `M`, whose statements never touch the four extra stacks.
4. `l3`: move `W` to `O`, tagged as second components (order restored).
5. `l4`: move the output of `M` to `T`. `l5`: move `T` to `O`, tagged as first components.
-/

namespace PEqualNP.Library.Machines

open Turing

/-- The four extra stacks. -/
inductive FX
  | I | W | T | O
  deriving DecidableEq

instance : Fintype FX :=
  Fintype.ofList [FX.I, FX.W, FX.T, FX.O] (fun x => by cases x <;> simp)

/-- The five extra labels. -/
inductive FL
  | l1 | l2 | l3 | l4 | l5
  deriving DecidableEq

instance : Fintype FL :=
  Fintype.ofList [FL.l1, FL.l2, FL.l3, FL.l4, FL.l5] (fun x => by cases x <;> simp)

variable (M : FinTM2)

/-- Stack alphabets of the composite. -/
@[reducible] def FstΓ : M.K ⊕ FX → Type
  | Sum.inl k => M.Γ k
  | Sum.inr FX.I => Bool ⊕ Bool
  | Sum.inr FX.W => Bool
  | Sum.inr FX.T => Bool
  | Sum.inr FX.O => Bool ⊕ Bool

/-- Labels of the composite. -/
abbrev FstΛ : Type := M.Λ ⊕ FL

/-- Internal state of the composite: that of `M` and one symbol in transit. -/
abbrev Fstσ : Type := M.σ × Option (Bool ⊕ Bool)

/-- The bit carried by a symbol in transit. -/
def bit : Option (Bool ⊕ Bool) → Bool
  | none => false
  | some (Sum.inl b) => b
  | some (Sum.inr b) => b

/-- Whether the symbol in transit is a first component. -/
def isFst : Option (Bool ⊕ Bool) → Bool
  | some (Sum.inl _) => true
  | _ => false

variable {M}

/-- A statement of `M` inside the composite. Halting becomes a jump to `l3`. -/
def trF : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (FstΓ M) (FstΛ M) (Fstσ M)
  | .push k f q => .push (Sum.inl k) (fun s => f s.1) (trF q)
  | .peek k f q => .peek (Sum.inl k) (fun s o => (f s.1 o, s.2)) (trF q)
  | .pop k f q => .pop (Sum.inl k) (fun s o => (f s.1 o, s.2)) (trF q)
  | .load a q => .load (fun s => (a s.1, s.2)) (trF q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (trF q₁) (trF q₂)
  | .goto f => .goto (fun s => Sum.inl (f s.1))
  | .halt => .goto (fun _ => Sum.inr FL.l3)

variable (M)

/-- The program of the composite. -/
def firstProg (e₀ : Bool → M.Γ M.k₀) (e₁ : M.Γ M.k₁ → Bool) :
    FstΛ M → TM2.Stmt (FstΓ M) (FstΛ M) (Fstσ M)
  | Sum.inl l => trF (M.m l)
  | Sum.inr FL.l1 =>
    .pop (Sum.inr FX.I) (fun s o => (s.1, o))
      (.branch (fun s => s.2.isSome)
        (.branch (fun s => isFst s.2)
          (.push (Sum.inr FX.T) (fun s => bit s.2) (.goto fun _ => Sum.inr FL.l1))
          (.push (Sum.inr FX.W) (fun s => bit s.2) (.goto fun _ => Sum.inr FL.l1)))
        (.goto fun _ => Sum.inr FL.l2))
  | Sum.inr FL.l2 =>
    .pop (Sum.inr FX.T) (fun s o => (s.1, o.map Sum.inl))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inl M.k₀) (fun s => e₀ (bit s.2)) (.goto fun _ => Sum.inr FL.l2))
        (.goto fun _ => Sum.inl M.main))
  | Sum.inr FL.l3 =>
    .pop (Sum.inr FX.W) (fun s o => (s.1, o.map Sum.inl))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inr FX.O) (fun s => Sum.inr (bit s.2)) (.goto fun _ => Sum.inr FL.l3))
        (.goto fun _ => Sum.inr FL.l4))
  | Sum.inr FL.l4 =>
    .pop (Sum.inl M.k₁) (fun s o => (s.1, o.map fun y => Sum.inl (e₁ y)))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inr FX.T) (fun s => bit s.2) (.goto fun _ => Sum.inr FL.l4))
        (.goto fun _ => Sum.inr FL.l5))
  | Sum.inr FL.l5 =>
    .pop (Sum.inr FX.T) (fun s o => (s.1, o.map Sum.inl))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inr FX.O) (fun s => Sum.inl (bit s.2)) (.goto fun _ => Sum.inr FL.l5))
        .halt)

/-- The composite machine. -/
def firstM (e₀ : Bool → M.Γ M.k₀) (e₁ : M.Γ M.k₁ → Bool) : FinTM2 :=
  haveI := M.kFin
  haveI := M.ΛFin
  haveI := M.σFin
  { K := M.K ⊕ FX
    k₀ := Sum.inr FX.I
    k₁ := Sum.inr FX.O
    Γ := FstΓ M
    Λ := FstΛ M
    main := Sum.inr FL.l1
    σ := Fstσ M
    initialState := (M.initialState, none)
    Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ Bool))
    m := firstProg M e₀ e₁ }

variable {M}

/-- All stacks of the composite: those of `M`, then `I`, `W`, `T`, `O`. -/
def fstk (S : ∀ k, List (M.Γ k)) (i : List (Bool ⊕ Bool)) (w t : List Bool)
    (o : List (Bool ⊕ Bool)) : ∀ k, List (FstΓ M k)
  | Sum.inl k => S k
  | Sum.inr FX.I => i
  | Sum.inr FX.W => w
  | Sum.inr FX.T => t
  | Sum.inr FX.O => o

section fstk

variable (S : ∀ k, List (M.Γ k)) (i : List (Bool ⊕ Bool)) (w t : List Bool)
  (o : List (Bool ⊕ Bool))

theorem fstk_set_M (k : M.K) (x : List (M.Γ k)) :
    Function.update (fstk S i w t o) (Sum.inl k) x = fstk (Function.update S k x) i w t o := by
  funext j
  rcases j with j | j
  · by_cases h : j = k
    · subst h
      rw [Function.update_self]
      show x = Function.update S j x j
      rw [Function.update_self]
    · rw [Function.update_of_ne (by simpa using h)]
      show S j = Function.update S k x j
      rw [Function.update_of_ne h]
  · rw [Function.update_of_ne (by simp)]; cases j <;> rfl

theorem fstk_set_I (i' : List (Bool ⊕ Bool)) :
    Function.update (fstk S i w t o) (Sum.inr FX.I) i' = fstk S i' w t o := by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl

theorem fstk_set_W (w' : List Bool) :
    Function.update (fstk S i w t o) (Sum.inr FX.W) w' = fstk S i w' t o := by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl

theorem fstk_set_T (t' : List Bool) :
    Function.update (fstk S i w t o) (Sum.inr FX.T) t' = fstk S i w t' o := by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl

theorem fstk_set_O (o' : List (Bool ⊕ Bool)) :
    Function.update (fstk S i w t o) (Sum.inr FX.O) o' = fstk S i w t o' := by
  funext j
  rcases j with j | (_ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl

end fstk

/-- Configurations of the composite. -/
abbrev FCfg1 (M : FinTM2) : Type := TM2.Cfg (FstΓ M) (FstΛ M) (Fstσ M)

/-- A configuration of `M` inside the composite; a halted `M` stands at `l3`. -/
def embF (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (w t : List Bool)
    (o : List (Bool ⊕ Bool)) (c : TM2.Cfg M.Γ M.Λ M.σ) : FCfg1 M :=
  ⟨some (c.l.elim (Sum.inr FL.l3) Sum.inl), (c.var, b), fstk c.stk i w t o⟩

theorem simF (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (w t : List Bool)
    (o : List (Bool ⊕ Bool)) (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (trF q) ((v, b) : Fstσ M) (fstk S i w t o) =
      embF b i w t o (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    have := ih v (Function.update S k (f v :: S k))
    rw [← fstk_set_M] at this
    exact this
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
    have := ih (f v (S k).head?) (Function.update S k (S k).tail)
    rw [← fstk_set_M] at this
    exact this
  | load a q ih => exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [trF, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => rfl
  | halt => rfl

theorem stepF (e₀ : Bool → M.Γ M.k₀) (e₁ : M.Γ M.k₁ → Bool) (b : Option (Bool ⊕ Bool))
    (i : List (Bool ⊕ Bool)) (w t : List Bool) (o : List (Bool ⊕ Bool))
    (c c' : TM2.Cfg M.Γ M.Λ M.σ) (h : TM2.step M.m c = some c') :
    TM2.step (firstProg M e₀ e₁) (embF b i w t o c) = some (embF b i w t o c') := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => simp [TM2.step] at h
  | some l =>
    simp only [TM2.step, Option.some.injEq] at h
    subst h
    exact congrArg some (simF b i w t o (M.m l) v S)

end PEqualNP.Library.Machines
end


-- ==== PEqualNP.Library.Machines.FirstRun
section

/-!
# The run of the first-component machine

Helper module (proofs only, no statement may use it). Five loops and the run of `M` in between,
then the time bound: the output of `M` is at most the input plus `maxPush M` per step.
-/

namespace PEqualNP.Library.Machines

open Turing

theorem iter_trans {σ : Type} (f : σ → Option σ) {a b : ℕ} {x y z : σ}
    (h₁ : (flip bind f)^[a] (some x) = some y) (h₂ : (flip bind f)^[b] (some y) = some z) :
    (flip bind f)^[b + a] (some x) = some z := by
  rw [Function.iterate_add_apply, h₁, h₂]

variable {M : FinTM2} (e₀ : Bool → M.Γ M.k₀) (e₁ : M.Γ M.k₁ → Bool)

section fstk
variable (S : ∀ k, List (M.Γ k)) (i : List (Bool ⊕ Bool)) (w t : List Bool)
  (o : List (Bool ⊕ Bool))
@[simp] theorem fstk_M (k : M.K) : fstk S i w t o (Sum.inl k) = S k := rfl
@[simp] theorem fstk_I : fstk S i w t o (Sum.inr FX.I) = i := rfl
@[simp] theorem fstk_W : fstk S i w t o (Sum.inr FX.W) = w := rfl
@[simp] theorem fstk_T : fstk S i w t o (Sum.inr FX.T) = t := rfl
@[simp] theorem fstk_O : fstk S i w t o (Sum.inr FX.O) = o := rfl
end fstk

variable (v : M.σ) (S : ∀ k, List (M.Γ k)) (w : List Bool) (o : List (Bool ⊕ Bool))

/-! ### `l1`: split the input -/

theorem f1_inl (b : Option (Bool ⊕ Bool)) (a : Bool) (i : List (Bool ⊕ Bool)) (t : List Bool) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr FL.l1), (v, b), fstk S (Sum.inl a :: i) w t o⟩ : FCfg1 M) =
      some ⟨some (Sum.inr FL.l1), (v, some (Sum.inl a)), fstk S i w (a :: t) o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_I, fstk_set_T, isFst, bit]

theorem f1_inr (b : Option (Bool ⊕ Bool)) (a : Bool) (i : List (Bool ⊕ Bool)) (t : List Bool) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr FL.l1), (v, b), fstk S (Sum.inr a :: i) w t o⟩ : FCfg1 M) =
      some ⟨some (Sum.inr FL.l1), (v, some (Sum.inr a)), fstk S i (a :: w) t o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_I, fstk_set_W, isFst, bit]

theorem f1_nil (b : Option (Bool ⊕ Bool)) (t : List Bool) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr FL.l1), (v, b), fstk S [] w t o⟩ : FCfg1 M) =
      some ⟨some (Sum.inr FL.l2), (v, none), fstk S [] w t o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_I]

theorem loop1 : ∀ (i : List (Bool ⊕ Bool)) (w t : List Bool) (b : Option (Bool ⊕ Bool)),
    (flip bind (TM2.step (firstProg M e₀ e₁)))^[i.length + 1]
        (some (⟨some (Sum.inr FL.l1), (v, b), fstk S i w t o⟩ : FCfg1 M)) =
      some ⟨some (Sum.inr FL.l2), (v, none),
        fstk S [] ((i.filterMap Sum.getRight?).reverse ++ w)
          ((i.filterMap Sum.getLeft?).reverse ++ t) o⟩ := by
  intro i
  induction i with
  | nil => intro w t b; exact f1_nil e₀ e₁ v S w o b t
  | cons x i ih =>
    intro w t b
    rw [List.length_cons, Function.iterate_succ_apply]
    cases x with
    | inl a =>
      have e : flip bind (TM2.step (firstProg M e₀ e₁))
          (some (⟨some (Sum.inr FL.l1), (v, b), fstk S (Sum.inl a :: i) w t o⟩ : FCfg1 M)) =
          some ⟨some (Sum.inr FL.l1), (v, some (Sum.inl a)), fstk S i w (a :: t) o⟩ :=
        f1_inl e₀ e₁ v S w o b a i t
      rw [e, ih]; simp [List.filterMap_cons]
    | inr a =>
      have e : flip bind (TM2.step (firstProg M e₀ e₁))
          (some (⟨some (Sum.inr FL.l1), (v, b), fstk S (Sum.inr a :: i) w t o⟩ : FCfg1 M)) =
          some ⟨some (Sum.inr FL.l1), (v, some (Sum.inr a)), fstk S i (a :: w) t o⟩ :=
        f1_inr e₀ e₁ v S w o b a i t
      rw [e, ih]; simp [List.filterMap_cons]

/-! ### `l2`: load the input stack of `M` -/

theorem f2_cons (b : Option (Bool ⊕ Bool)) (a : Bool) (t : List Bool) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr FL.l2), (v, b), fstk S [] w (a :: t) o⟩ : FCfg1 M) =
      some ⟨some (Sum.inr FL.l2), (v, some (Sum.inl a)),
        fstk (Function.update S M.k₀ (e₀ a :: S M.k₀)) [] w t o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_T, fstk_set_M, bit]

theorem f2_nil (b : Option (Bool ⊕ Bool)) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr FL.l2), (v, b), fstk S [] w [] o⟩ : FCfg1 M) =
      some ⟨some (Sum.inl M.main), (v, none), fstk S [] w [] o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_T]

theorem loop2 : ∀ (t : List Bool) (S : ∀ k, List (M.Γ k)) (b : Option (Bool ⊕ Bool)),
    (flip bind (TM2.step (firstProg M e₀ e₁)))^[t.length + 1]
        (some (⟨some (Sum.inr FL.l2), (v, b), fstk S [] w t o⟩ : FCfg1 M)) =
      some ⟨some (Sum.inl M.main), (v, none),
        fstk (Function.update S M.k₀ (t.reverse.map e₀ ++ S M.k₀)) [] w [] o⟩ := by
  intro t
  induction t with
  | nil =>
    intro S b
    have : Function.update S M.k₀ (([] : List Bool).reverse.map e₀ ++ S M.k₀) = S := by simp
    rw [this]
    exact f2_nil e₀ e₁ v S w o b
  | cons a t ih =>
    intro S b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (firstProg M e₀ e₁))
        (some (⟨some (Sum.inr FL.l2), (v, b), fstk S [] w (a :: t) o⟩ : FCfg1 M)) =
        some ⟨some (Sum.inr FL.l2), (v, some (Sum.inl a)),
          fstk (Function.update S M.k₀ (e₀ a :: S M.k₀)) [] w t o⟩ := f2_cons e₀ e₁ v S w o b a t
    rw [e, ih]; simp

/-! ### `l3`: the second component goes to the output -/

theorem f3_cons (b : Option (Bool ⊕ Bool)) (a : Bool) (w : List Bool) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr FL.l3), (v, b), fstk S [] (a :: w) [] o⟩ : FCfg1 M) =
      some ⟨some (Sum.inr FL.l3), (v, some (Sum.inl a)), fstk S [] w [] (Sum.inr a :: o)⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_W, fstk_set_O, bit]

theorem f3_nil (b : Option (Bool ⊕ Bool)) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr FL.l3), (v, b), fstk S [] [] [] o⟩ : FCfg1 M) =
      some ⟨some (Sum.inr FL.l4), (v, none), fstk S [] [] [] o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_W]

theorem loop3 : ∀ (w : List Bool) (o : List (Bool ⊕ Bool)) (b : Option (Bool ⊕ Bool)),
    (flip bind (TM2.step (firstProg M e₀ e₁)))^[w.length + 1]
        (some (⟨some (Sum.inr FL.l3), (v, b), fstk S [] w [] o⟩ : FCfg1 M)) =
      some ⟨some (Sum.inr FL.l4), (v, none), fstk S [] [] [] (w.reverse.map Sum.inr ++ o)⟩ := by
  intro w
  induction w with
  | nil => intro o b; exact f3_nil e₀ e₁ v S o b
  | cons a w ih =>
    intro o b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (firstProg M e₀ e₁))
        (some (⟨some (Sum.inr FL.l3), (v, b), fstk S [] (a :: w) [] o⟩ : FCfg1 M)) =
        some ⟨some (Sum.inr FL.l3), (v, some (Sum.inl a)), fstk S [] w [] (Sum.inr a :: o)⟩ :=
      f3_cons e₀ e₁ v S o b a w
    rw [e, ih]; simp

/-! ### `l4`: the output of `M` goes to the temporary stack -/

theorem f4_cons (b : Option (Bool ⊕ Bool)) (y : M.Γ M.k₁) (m : List (M.Γ M.k₁)) (t : List Bool) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr FL.l4), (v, b), fstk (Function.update S M.k₁ (y :: m)) [] [] t o⟩ :
          FCfg1 M) =
      some ⟨some (Sum.inr FL.l4), (v, some (Sum.inl (e₁ y))),
        fstk (Function.update S M.k₁ m) [] [] (e₁ y :: t) o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_T, fstk_set_M, bit]

theorem f4_nil (b : Option (Bool ⊕ Bool)) (t : List Bool) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr FL.l4), (v, b), fstk (Function.update S M.k₁ []) [] [] t o⟩ : FCfg1 M) =
      some ⟨some (Sum.inr FL.l5), (v, none), fstk (Function.update S M.k₁ []) [] [] t o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_M]

theorem loop4 : ∀ (m : List (M.Γ M.k₁)) (t : List Bool) (b : Option (Bool ⊕ Bool)),
    (flip bind (TM2.step (firstProg M e₀ e₁)))^[m.length + 1]
        (some (⟨some (Sum.inr FL.l4), (v, b), fstk (Function.update S M.k₁ m) [] [] t o⟩ :
          FCfg1 M)) =
      some ⟨some (Sum.inr FL.l5), (v, none),
        fstk (Function.update S M.k₁ []) [] [] (m.reverse.map e₁ ++ t) o⟩ := by
  intro m
  induction m with
  | nil => intro t b; exact f4_nil e₀ e₁ v S o b t
  | cons y m ih =>
    intro t b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (firstProg M e₀ e₁))
        (some (⟨some (Sum.inr FL.l4), (v, b), fstk (Function.update S M.k₁ (y :: m)) [] [] t o⟩ :
          FCfg1 M)) =
        some ⟨some (Sum.inr FL.l4), (v, some (Sum.inl (e₁ y))),
          fstk (Function.update S M.k₁ m) [] [] (e₁ y :: t) o⟩ := f4_cons e₀ e₁ v S o b y m t
    rw [e, ih]; simp

/-! ### `l5`: the first component goes to the output -/

theorem f5_cons (b : Option (Bool ⊕ Bool)) (a : Bool) (t : List Bool) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr FL.l5), (v, b), fstk S [] [] (a :: t) o⟩ : FCfg1 M) =
      some ⟨some (Sum.inr FL.l5), (v, some (Sum.inl a)), fstk S [] [] t (Sum.inl a :: o)⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_T, fstk_set_O, bit]

theorem f5_nil (b : Option (Bool ⊕ Bool)) :
    TM2.step (firstProg M e₀ e₁)
        (⟨some (Sum.inr FL.l5), (v, b), fstk S [] [] [] o⟩ : FCfg1 M) =
      some ⟨none, (v, none), fstk S [] [] [] o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_T]

theorem loop5 : ∀ (t : List Bool) (o : List (Bool ⊕ Bool)) (b : Option (Bool ⊕ Bool)),
    (flip bind (TM2.step (firstProg M e₀ e₁)))^[t.length + 1]
        (some (⟨some (Sum.inr FL.l5), (v, b), fstk S [] [] t o⟩ : FCfg1 M)) =
      some ⟨none, (v, none), fstk S [] [] [] (t.reverse.map Sum.inl ++ o)⟩ := by
  intro t
  induction t with
  | nil => intro o b; exact f5_nil e₀ e₁ v S o b
  | cons a t ih =>
    intro o b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (firstProg M e₀ e₁))
        (some (⟨some (Sum.inr FL.l5), (v, b), fstk S [] [] (a :: t) o⟩ : FCfg1 M)) =
        some ⟨some (Sum.inr FL.l5), (v, some (Sum.inl a)), fstk S [] [] t (Sum.inl a :: o)⟩ :=
      f5_cons e₀ e₁ v S o b a t
    rw [e, ih]; simp

end PEqualNP.Library.Machines
end


-- ==== PEqualNP.Library.Machines.FirstPoly
section

/-!
# Running a polynomial-time function on the first component of a pair is polynomial time

Helper module (proofs only, no statement may use it).
-/

namespace PEqualNP.Library.Machines

open Turing PEqualNP.Library

variable {M : FinTM2} (e₀ : Bool → M.Γ M.k₀) (e₁ : M.Γ M.k₁ → Bool)

theorem fstk_nil : (fstk (fun _ => []) [] [] [] [] : ∀ k, List (FstΓ M k)) = fun _ => [] := by
  funext j; rcases j with j | (_ | _ | _ | _) <;> rfl

theorem fstk_nil_I (i : List (Bool ⊕ Bool)) :
    (fstk (fun _ => []) i [] [] [] : ∀ k, List (FstΓ M k)) =
      Function.update (fun _ => [] : ∀ k, List (FstΓ M k)) (Sum.inr FX.I) i :=
  (fstk_set_I (fun _ => []) [] [] [] [] i).symm.trans (by rw [fstk_nil])

theorem fstk_nil_O (o : List (Bool ⊕ Bool)) :
    (fstk (fun _ => []) [] [] [] o : ∀ k, List (FstΓ M k)) =
      Function.update (fun _ => [] : ∀ k, List (FstΓ M k)) (Sum.inr FX.O) o :=
  (fstk_set_O (fun _ => []) [] [] [] [] o).symm.trans (by rw [fstk_nil])

theorem embF_init (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (w t : List Bool)
    (o : List (Bool ⊕ Bool)) (l : List (M.Γ M.k₀)) :
    embF b i w t o (initList M l) =
      (⟨some (Sum.inl M.main), (M.initialState, b),
        fstk (Function.update (fun _ => []) M.k₀ l) i w t o⟩ : FCfg1 M) := by
  rw [initList_eq]; rfl

theorem embF_halt (b : Option (Bool ⊕ Bool)) (i : List (Bool ⊕ Bool)) (w t : List Bool)
    (o : List (Bool ⊕ Bool)) (m : List (M.Γ M.k₁)) :
    embF b i w t o (haltList M m) =
      (⟨some (Sum.inr FL.l3), (M.initialState, b),
        fstk (Function.update (fun _ => []) M.k₁ m) i w t o⟩ : FCfg1 M) := by
  rw [haltList_eq]; rfl

theorem filterMap_const_none {γ δ : Type} (l : List γ) :
    l.filterMap (fun _ => (none : Option δ)) = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp

theorem encodePair_left (x w : List Bool) :
    (encodePair (x, w)).filterMap Sum.getLeft? = x := by
  have h1 : (Sum.getLeft? ∘ (Sum.inl : Bool → Bool ⊕ Bool) : Bool → Option Bool) = some := rfl
  have h2 : (Sum.getLeft? ∘ (Sum.inr : Bool → Bool ⊕ Bool) : Bool → Option Bool) = fun _ => none := rfl
  simp only [encodePair, List.filterMap_append, List.filterMap_map, h1, h2,
    List.filterMap_some, filterMap_const_none, List.append_nil]

theorem encodePair_right (x w : List Bool) :
    (encodePair (x, w)).filterMap Sum.getRight? = w := by
  have h1 : (Sum.getRight? ∘ (Sum.inl : Bool → Bool ⊕ Bool) : Bool → Option Bool) = fun _ => none := rfl
  have h2 : (Sum.getRight? ∘ (Sum.inr : Bool → Bool ⊕ Bool) : Bool → Option Bool) = some := rfl
  simp only [encodePair, List.filterMap_append, List.filterMap_map, h1, h2,
    List.filterMap_some, filterMap_const_none, List.nil_append]

theorem encodePair_length (x w : List Bool) :
    (encodePair (x, w)).length = x.length + w.length := by
  simp [encodePair]

/-- The run of the composite on a pair. -/
theorem first_run (x w0 : List Bool) (m : List (M.Γ M.k₁)) (s : ℕ)
    (h : (flip bind (TM2.step M.m))^[s] (some (initList M (x.map e₀))) = some (haltList M m)) :
    ∃ n, n ≤ s + 2 * x.length + 2 * w0.length + 2 * m.length + 5 ∧
      (flip bind (TM2.step (firstProg M e₀ e₁)))^[n]
          (some (initList (firstM M e₀ e₁) (encodePair (x, w0)))) =
        some (haltList (firstM M e₀ e₁) (encodePair (m.map e₁, w0))) := by
  have q1 : (flip bind (TM2.step (firstProg M e₀ e₁)))^[(encodePair (x, w0)).length + 1]
      (some (initList (firstM M e₀ e₁) (encodePair (x, w0)))) =
      some (⟨some (Sum.inr FL.l2), (M.initialState, none),
        fstk (fun _ => []) [] w0.reverse x.reverse []⟩ : FCfg1 M) := by
    have := loop1 e₀ e₁ M.initialState (fun _ => []) [] (encodePair (x, w0)) [] [] none
    rw [encodePair_left, encodePair_right, List.append_nil, List.append_nil, fstk_nil_I] at this
    exact (congrArg (fun c => (flip bind (TM2.step (firstProg M e₀ e₁)))^[
      (encodePair (x, w0)).length + 1] (some c))
      (initList_eq (firstM M e₀ e₁) (encodePair (x, w0)))).trans this
  have q2 : (flip bind (TM2.step (firstProg M e₀ e₁)))^[x.reverse.length + 1]
      (some (⟨some (Sum.inr FL.l2), (M.initialState, none),
        fstk (fun _ => []) [] w0.reverse x.reverse []⟩ : FCfg1 M)) =
      some (embF none [] w0.reverse [] [] (initList M (x.map e₀))) := by
    have := loop2 e₀ e₁ M.initialState w0.reverse [] x.reverse (fun _ => []) none
    rw [embF_init]
    simpa using this
  have q3 := simulate (TM2.step M.m) (TM2.step (firstProg M e₀ e₁))
    (embF none [] w0.reverse [] []) (stepF e₀ e₁ none [] w0.reverse [] []) s _ _ h
  rw [embF_halt] at q3
  have q4 : (flip bind (TM2.step (firstProg M e₀ e₁)))^[w0.reverse.length + 1]
      (some (⟨some (Sum.inr FL.l3), (M.initialState, none),
        fstk (Function.update (fun _ => []) M.k₁ m) [] w0.reverse [] []⟩ : FCfg1 M)) =
      some (⟨some (Sum.inr FL.l4), (M.initialState, none),
        fstk (Function.update (fun _ => []) M.k₁ m) [] [] [] (w0.map Sum.inr)⟩ : FCfg1 M) := by
    have := loop3 e₀ e₁ M.initialState (Function.update (fun _ => []) M.k₁ m) w0.reverse [] none
    simpa using this
  have q5 : (flip bind (TM2.step (firstProg M e₀ e₁)))^[m.length + 1]
      (some (⟨some (Sum.inr FL.l4), (M.initialState, none),
        fstk (Function.update (fun _ => []) M.k₁ m) [] [] [] (w0.map Sum.inr)⟩ : FCfg1 M)) =
      some (⟨some (Sum.inr FL.l5), (M.initialState, none),
        fstk (fun _ => []) [] [] (m.reverse.map e₁) (w0.map Sum.inr)⟩ : FCfg1 M) := by
    have := loop4 e₀ e₁ M.initialState (fun _ => []) (w0.map Sum.inr) m [] none
    simpa using this
  have q6 : (flip bind (TM2.step (firstProg M e₀ e₁)))^[(m.reverse.map e₁).length + 1]
      (some (⟨some (Sum.inr FL.l5), (M.initialState, none),
        fstk (fun _ => []) [] [] (m.reverse.map e₁) (w0.map Sum.inr)⟩ : FCfg1 M)) =
      some (haltList (firstM M e₀ e₁) (encodePair (m.map e₁, w0))) := by
    have := loop5 e₀ e₁ M.initialState (fun _ => []) (m.reverse.map e₁) (w0.map Sum.inr) none
    rw [fstk_nil_O] at this
    refine this.trans (Eq.trans ?_
      (congrArg some (haltList_eq (firstM M e₀ e₁) (encodePair (m.map e₁, w0)))).symm)
    simp [encodePair]
    rfl
  refine ⟨_, ?_, iter_trans _ (iter_trans _ (iter_trans _ (iter_trans _ (iter_trans _ q1 q2) q3)
    q4) q5) q6⟩
  simp only [encodePair_length, List.length_reverse, List.length_map]
  omega

/-- If `f` is polynomial-time computable on binary strings then so is `(x, w) ↦ (f x, w)` on the
pair encoding. -/
theorem first_polyTime (f : List Bool → List Bool)
    (c : TM2ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) f) :
    Nonempty (TM2ComputableInPolyTime encodePair encodePair
      (fun p : List Bool × List Bool => (f p.1, p.2))) := by
  let e₀ : Bool → c.tm.Γ c.tm.k₀ := c.inputAlphabet.invFun
  let e₁ : c.tm.Γ c.tm.k₁ → Bool := c.outputAlphabet
  let T : Polynomial ℕ :=
    c.time + Polynomial.C 2 * (Polynomial.X + Polynomial.C (maxPush c.tm) * c.time) +
      Polynomial.C 2 * Polynomial.X + Polynomial.C 5
  have key : ∀ p : List Bool × List Bool, ∃ n, n ≤ T.eval (encodePair p).length ∧
      (flip bind (TM2.step (firstProg c.tm e₀ e₁)))^[n]
          (some (initList (firstM c.tm e₀ e₁) (encodePair p))) =
        some (haltList (firstM c.tm e₀ e₁) (encodePair (f p.1, p.2))) := by
    rintro ⟨x, w⟩
    have hs : ∃ s, s ≤ Polynomial.eval x.length c.time ∧
        (flip bind (TM2.step c.tm.m))^[s] (some (initList c.tm (x.map e₀))) =
          some (haltList c.tm (List.map c.outputAlphabet.invFun (f x))) :=
      ⟨(c.outputsFun x).steps, (c.outputsFun x).steps_le_m, (c.outputsFun x).evals_in_steps⟩
    obtain ⟨s, b1, h⟩ := hs
    obtain ⟨n, hn, hrun⟩ := first_run e₀ e₁ x w _ s h
    have hm : (List.map c.outputAlphabet.invFun (f x)).map e₁ = f x := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id (f x)]
      exact List.map_congr_left fun y _ => c.outputAlphabet.right_inv y
    rw [hm] at hrun
    refine ⟨n, hn.trans ?_, hrun⟩
    have h' := h
    rw [haltList_eq, initList_eq] at h'
    have hlen := run_length c.tm c.tm.k₁ s _ _ h'
    simp only [Function.update_self, List.length_map] at hlen
    have hin : ((Function.update (fun _ => [] : ∀ k, List (c.tm.Γ k)) c.tm.k₀ (x.map e₀))
        c.tm.k₁).length ≤ x.length := by
      by_cases hk : c.tm.k₁ = c.tm.k₀
      · rw [hk, Function.update_self, List.length_map]
      · rw [Function.update_of_ne hk]; simp
    have b2 : Polynomial.eval x.length c.time ≤ Polynomial.eval (x.length + w.length) c.time :=
      eval_mono _ (by omega)
    have hmul : maxPush c.tm * s ≤
        maxPush c.tm * Polynomial.eval (x.length + w.length) c.time :=
      Nat.mul_le_mul_left _ (b1.trans b2)
    simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, encodePair_length, List.length_map]
    omega
  exact ⟨{
    tm := firstM c.tm e₀ e₁
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := T
    outputsFun := fun p =>
      { steps := Classical.choose (key p)
        evals_in_steps := by
          have hm : ∀ (γ : Type) (l : List γ), List.map (Equiv.refl γ).invFun l = l :=
            fun γ l => by simp
          exact (congrArg (fun l => (flip bind (TM2.step (firstProg c.tm e₀ e₁)))^[
            Classical.choose (key p)] (some (initList (firstM c.tm e₀ e₁) l)))
            (hm _ (encodePair p))).trans ((Classical.choose_spec (key p)).2.trans
            (congrArg (fun l => some (haltList (firstM c.tm e₀ e₁) l))
              (hm _ (encodePair (f p.1, p.2))).symm))
        steps_le_m := (Classical.choose_spec (key p)).1 } }⟩

end PEqualNP.Library.Machines
end


-- ==== PEqualNP.Library.Machines.Pairing
section

/-!
# Pairing combinators for polynomial-time computable functions

Helper module (proofs only, no statement may use it).

Small closure properties of `PEqualNP.Library.ComputableInPolyTime` on binary strings and on
pairs of binary strings written with `PEqualNP.Library.encodePair`: composition, swapping,
duplication, the two projections, concatenation, acting on one component, and pairing two
functions. They are all obtained from the machines built in the neighbouring modules.
-/

namespace PEqualNP.Library.Machines

open PEqualNP.Library

private theorem filterMap_map_some_bm29 {α β γ : Type} (h : α → β) (φ : β → Option γ) (g : α → γ)
    (hφ : ∀ a, φ (h a) = some (g a)) (l : List α) : (l.map h).filterMap φ = l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [hφ, ih]

private theorem filterMap_map_none_bm29 {α β γ : Type} (h : α → β) (φ : β → Option γ)
    (hφ : ∀ a, φ (h a) = none) (l : List α) : (l.map h).filterMap φ = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [hφ, ih]

/-- Composition of polynomial-time computable functions. -/
theorem cpt_comp {α β γ αΓ βΓ γΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {ec : γ → List γΓ} {f : α → β} {g : β → γ}
    (hf : PEqualNP.Library.ComputableInPolyTime ea eb f)
    (hg : PEqualNP.Library.ComputableInPolyTime eb ec g) :
    PEqualNP.Library.ComputableInPolyTime ea ec (fun a => g (f a)) := by
  obtain ⟨c1⟩ := hf
  obtain ⟨c2⟩ := hg
  exact comp_polyTime ea eb ec f g c1 c2

/-- Swapping the two components of a pair. -/
theorem cpt_swap :
    PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
      PEqualNP.Library.encodePair (fun p : List Bool × List Bool => (p.2, p.1)) := by
  refine twoPass_polyTime _ _ _
    (fun s : Bool ⊕ Bool => Sum.elim (fun _ => none) (fun b => some (Sum.inl b)) s)
    (fun s : Bool ⊕ Bool => Sum.elim (fun b => some (Sum.inr b)) (fun _ => none) s) ?_
  rintro ⟨x, w⟩
  simp only [encodePair, List.filterMap_append]
  rw [filterMap_map_none_bm29 Sum.inl _ (fun _ => rfl) x,
    filterMap_map_some_bm29 Sum.inr _ Sum.inl (fun _ => rfl) w,
    filterMap_map_some_bm29 Sum.inl _ Sum.inr (fun _ => rfl) x,
    filterMap_map_none_bm29 Sum.inr _ (fun _ => rfl) w]
  simp

/-- Duplicating a string. -/
theorem cpt_dup :
    PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x)
      PEqualNP.Library.encodePair (fun x : List Bool => (x, x)) := by
  refine twoPass_polyTime _ _ _
    (fun b : Bool => some (Sum.inl b)) (fun b : Bool => some (Sum.inr b)) ?_
  intro x
  have h1 := filterMap_map_some_bm29 (fun b : Bool => b) (fun b : Bool => some (Sum.inl (β := Bool) b))
    Sum.inl (fun _ => rfl) x
  have h2 := filterMap_map_some_bm29 (fun b : Bool => b) (fun b : Bool => some (Sum.inr (α := Bool) b))
    Sum.inr (fun _ => rfl) x
  simp only [List.map_id'] at h1 h2
  simp only [encodePair, h1, h2]

/-- The first projection. -/
theorem cpt_fst :
    PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
      (fun x : List Bool => x) (fun p : List Bool × List Bool => p.1) := by
  refine filterMap_polyTime _ _ _
    (fun s : Bool ⊕ Bool => Sum.elim (fun b => some b) (fun _ => none) s) ?_
  rintro ⟨x, w⟩
  simp only [encodePair, List.filterMap_append]
  rw [filterMap_map_some_bm29 Sum.inl _ (fun b => b) (fun _ => rfl) x,
    filterMap_map_none_bm29 Sum.inr _ (fun _ => rfl) w]
  simp

/-- The second projection. -/
theorem cpt_snd :
    PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
      (fun x : List Bool => x) (fun p : List Bool × List Bool => p.2) := by
  refine filterMap_polyTime _ _ _
    (fun s : Bool ⊕ Bool => Sum.elim (fun _ => none) (fun b => some b) s) ?_
  rintro ⟨x, w⟩
  simp only [encodePair, List.filterMap_append]
  rw [filterMap_map_none_bm29 Sum.inl _ (fun _ => rfl) x,
    filterMap_map_some_bm29 Sum.inr _ (fun b => b) (fun _ => rfl) w]
  simp

/-- Concatenating the two components of a pair. -/
theorem cpt_append :
    PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
      (fun x : List Bool => x) (fun p : List Bool × List Bool => p.1 ++ p.2) := by
  refine filterMap_polyTime _ _ _
    (fun s : Bool ⊕ Bool => Sum.elim (fun b => some b) (fun b => some b) s) ?_
  rintro ⟨x, w⟩
  simp only [encodePair, List.filterMap_append]
  rw [filterMap_map_some_bm29 Sum.inl _ (fun b => b) (fun _ => rfl) x,
    filterMap_map_some_bm29 Sum.inr _ (fun b => b) (fun _ => rfl) w]
  simp

/-- Acting on the first component of a pair. -/
theorem cpt_first {f : List Bool → List Bool}
    (hf : PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x)
      (fun x : List Bool => x) f) :
    PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
      PEqualNP.Library.encodePair (fun p : List Bool × List Bool => (f p.1, p.2)) := by
  obtain ⟨c⟩ := hf
  exact first_polyTime f c

/-- Acting on the second component of a pair. -/
theorem cpt_second {g : List Bool → List Bool}
    (hg : PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x)
      (fun x : List Bool => x) g) :
    PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
      PEqualNP.Library.encodePair (fun p : List Bool × List Bool => (p.1, g p.2)) :=
  cpt_comp (cpt_comp cpt_swap (cpt_first hg)) cpt_swap

/-- Pairing two functions of the same string. -/
theorem cpt_pair {f g : List Bool → List Bool}
    (hf : PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x)
      (fun x : List Bool => x) f)
    (hg : PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x)
      (fun x : List Bool => x) g) :
    PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x)
      PEqualNP.Library.encodePair (fun x : List Bool => (f x, g x)) :=
  cpt_comp (cpt_comp cpt_dup (cpt_second hg)) (cpt_first hf)

/-- The identity on strings. -/
theorem cpt_id :
    PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x)
      (fun x : List Bool => x) (fun x : List Bool => x) := by
  refine filterMap_polyTime _ _ _ (fun b : Bool => some b) ?_
  intro x
  have h := filterMap_map_some_bm29 (fun b : Bool => b) (fun b : Bool => some b) (fun b => b)
    (fun _ => rfl) x
  simp only [List.map_id'] at h
  exact h.symm

end PEqualNP.Library.Machines
end


-- ==== PEqualNP.TMC.Bridge
section

/-! # Bridges between the hub's encodings and the calculator

* `bitsOut_polyTime : ComputableInPolyTime encodeNat Nat.bits id`
* `bitsIn_polyTime  : ComputableInPolyTime Nat.bits encodeNat id`
* `eIn_polyTime`    : `true^a false true^b false (Nat.bits c)` ↦ `encodeNat a ++ encodeNat b ++ encodeNat c`
* `ofCalc`          : any calculator program for `f (a, b, c)` gives
                      `ComputableInPolyTime E Nat.bits f` for that input format `E`.
-/

namespace TMC.Bridge
open TMC Prog TMC.Add TMC.ZipNat TMC.Conv PEqualNP.CircuitLowerBounds

/-! ### encodeNat → raw bits -/

def outP : BP 6 :=
  .seq (.blk (TMC.B.peekA 0 .done)) (.seq (.whil (accSat id) (.blk (outB 0 2)))
    (.seq (.blk (TMC.B.popA 0 .done)) (moveTo 2 [1])))

theorem outP_run (A : List Bool) : ∃ t, t ≤ 4 * A.length + 6 ∧
    Run outP (none, mk (pairs A ++ [false]) [] [] [] [] []) (none, mk [] A [] [] [] []) t := by
  have h1 := Run.blk (TMC.B.peekA 0 .done : BB 6) (none, mk (pairs A ++ [false]) [] [] [] [] [])
  have e1 : Blk.run (TMC.B.peekA 0 .done : BB 6) (none, mk (pairs A ++ [false]) [] [] [] [] []) =
      ((mk (pairs A ++ [false]) [] [] [] [] [] 0).head?, mk (pairs A ++ [false]) [] [] [] [] []) := by
    simp [TMC.B.peekA, Blk.run]
  rw [e1] at h1
  obtain ⟨t2, ht2, h2⟩ := outL_run (0 : Fin 6) 2 (by decide) [] A (mk (pairs A ++ [false]) [] [] [] [] []) (by simp [mk])
  have e2 : Function.update (Function.update (mk (pairs A ++ [false]) [] [] [] [] []) 0 [false]) 2
      (A.reverse ++ mk (pairs A ++ [false]) [] [] [] [] [] 2) = mk [false] [] A.reverse [] [] [] := by
    funext k; fin_cases k <;> simp [mk, Function.update_apply]
  rw [e2] at h2
  have h3 := Run.blk (TMC.B.popA 0 .done : BB 6) (some false, mk [false] [] A.reverse [] [] [])
  have e3 : Blk.run (TMC.B.popA 0 .done : BB 6) (some false, mk [false] [] A.reverse [] [] []) =
      (some false, mk [] [] A.reverse [] [] []) := by
    simp only [TMC.B.popA, Blk.run]
    refine Prod.ext (by simp [mk]) ?_
    funext k; fin_cases k <;> simp [mk, Function.update_apply]
  rw [e3] at h3
  have h4 := moveTo_run (2 : Fin 6) [1] (by simp) (by simp) (some false) (mk [] [] A.reverse [] [] [])
  have e4 : moveToS (2 : Fin 6) [1] (mk [] [] A.reverse [] [] []) = mk [] A [] [] [] [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e4] at h4
  refine ⟨_, ?_, Run.seq h1 (Run.seq h2 (Run.seq h3 h4))⟩
  simp [mk]; omega

theorem bitsOut_polyTime : PEqualNP.Library.ComputableInPolyTime encodeNat Nat.bits (fun m => m) := by
  refine computableInPolyTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ outP 0 1 none
    (Equiv.refl _) (Equiv.refl _) (Polynomial.C 4 * Polynomial.X + Polynomial.C 7) (fun m => ?_)
  obtain ⟨t, ht, hr⟩ := outP_run (Nat.bits m)
  simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1]
  refine ⟨t, ?_, by simpa [encodeNat, pairs] using hr⟩
  simp [encodeNat]
  have h1 : (pairs (Nat.bits m)).length = 2 * (Nat.bits m).length := length_pairs _
  simp [pairs] at h1
  omega

/-! ### raw bits → encodeNat -/

def inP : BP 6 :=
  .seq (.blk (TMC.B.pushC 1 false (TMC.B.peekA 0 .done))) (.seq (.whil full (.blk (inB 0 2))) (moveTo 2 [1]))

theorem inP_run (A : List Bool) : ∃ t, t ≤ 6 * A.length + 4 ∧
    Run inP (none, mk A [] [] [] [] []) (none, mk [] (pairs A ++ [false]) [] [] [] []) t := by
  have h1 := Run.blk (TMC.B.pushC 1 false (TMC.B.peekA 0 .done) : BB 6) (none, mk A [] [] [] [] [])
  have e1 : Blk.run (TMC.B.pushC 1 false (TMC.B.peekA 0 .done) : BB 6) (none, mk A [] [] [] [] []) =
      ((mk A [false] [] [] [] [] 0).head?, mk A [false] [] [] [] []) := by
    simp only [TMC.B.pushC, TMC.B.peekA, Blk.run]
    refine Prod.ext (by simp [mk]) ?_
    funext k; fin_cases k <;> simp [mk, Function.update_apply]
  rw [e1] at h1
  obtain ⟨t2, ht2, h2⟩ := inL_run (0 : Fin 6) 2 (by decide) A (mk A [false] [] [] [] []) (by simp [mk])
  have e2 : Function.update (Function.update (mk A [false] [] [] [] []) 0 []) 2
      ((pairs A).reverse ++ mk A [false] [] [] [] [] 2) = mk [] [false] (pairs A).reverse [] [] [] := by
    funext k; fin_cases k <;> simp [mk, Function.update_apply]
  rw [e2] at h2
  have h3 := moveTo_run (2 : Fin 6) [1] (by simp) (by simp) none (mk [] [false] (pairs A).reverse [] [] [])
  have e3 : moveToS (2 : Fin 6) [1] (mk [] [false] (pairs A).reverse [] [] []) = mk [] (pairs A ++ [false]) [] [] [] [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e3] at h3
  refine ⟨_, ?_, Run.seq h1 (Run.seq h2 h3)⟩
  have : (pairs A).length = 2 * A.length := length_pairs _
  simp [mk]; omega

theorem bitsIn_polyTime : PEqualNP.Library.ComputableInPolyTime Nat.bits encodeNat (fun m => m) := by
  refine computableInPolyTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ inP 0 1 none
    (Equiv.refl _) (Equiv.refl _) (Polynomial.C 6 * Polynomial.X + Polynomial.C 5) (fun m => ?_)
  obtain ⟨t, ht, hr⟩ := inP_run (Nat.bits m)
  simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1]
  refine ⟨t, ?_, by simpa [encodeNat, pairs] using hr⟩
  simp; omega

/-! ### the unary-unary-bits input format -/

/-- The input format `true^a false true^b false (Nat.bits c)`. -/
abbrev EU : ℕ × ℕ × ℕ → List Bool := fun p =>
  List.replicate p.1 true ++ false :: List.replicate p.2.1 true ++ false :: Nat.bits p.2.2

abbrev E3c : ℕ × ℕ × ℕ → List Bool := fun p => encodeNat p.1 ++ encodeNat p.2.1 ++ encodeNat p.2.2

def eP : BP 6 :=
  .seq (.blk (TMC.B.peekA 0 .done)) (.seq (cntL 0 2 5)
  (.seq (.blk (TMC.B.popA 0 (TMC.B.peekA 0 .done))) (.seq (cntL 0 3 5)
  (.seq (.blk (TMC.B.popA 0 (TMC.B.pushC 1 false (TMC.B.peekA 0 .done)))) (.seq (.whil full (.blk (inB 0 4)))
  (.seq (moveTo 4 [1])
  (.seq (.blk (TMC.B.pushC 1 false (TMC.B.peekA 3 .done))) (.seq (.whil full (.blk (inB 3 4)))
  (.seq (moveTo 4 [1])
  (.seq (.blk (TMC.B.pushC 1 false (TMC.B.peekA 2 .done))) (.seq (.whil full (.blk (inB 2 4)))
  (moveTo 4 [1]))))))))))))

theorem eP_run (a b : ℕ) (C : List Bool) : ∃ t,
    t ≤ a * (4 * a + 9) + b * (4 * b + 9) + 6 * a + 6 * b + 6 * C.length + 20 ∧
    Run eP (none, mk (List.replicate a true ++ false :: (List.replicate b true ++ false :: C)) [] [] [] [] [])
      (none, mk [] (pairs (Nat.bits a) ++ false :: (pairs (Nat.bits b) ++ false :: (pairs C ++ [false])))
        [] [] [] []) t := by
  set A := Nat.bits a with hA
  set B := Nat.bits b with hB
  set R := List.replicate b true ++ false :: C with hR
  -- 1
  have h1 := Run.blk (TMC.B.peekA 0 .done : BB 6) (none, mk (List.replicate a true ++ false :: R) [] [] [] [] [])
  have e1 : Blk.run (TMC.B.peekA 0 .done : BB 6) (none, mk (List.replicate a true ++ false :: R) [] [] [] [] []) =
      ((mk (List.replicate a true ++ false :: R) [] [] [] [] [] 0).head?,
        mk (List.replicate a true ++ false :: R) [] [] [] [] []) := by
    simp [TMC.B.peekA, Blk.run]
  rw [e1] at h1
  -- 2
  obtain ⟨t2, ht2, h2⟩ := cntL_run (0 : Fin 6) 2 5 (by decide) (by decide) (by decide) R a 0
    (mk (List.replicate a true ++ false :: R) [] [] [] [] []) (by simp [mk]) (by simp [mk]) (by simp [mk])
  have e2 : Function.update (Function.update (mk (List.replicate a true ++ false :: R) [] [] [] [] []) 0
      (false :: R)) 2 (Nat.bits (0 + a)) = mk (false :: R) [] A [] [] [] := by
    funext k; fin_cases k <;> simp [mk, Function.update_apply, hA]
  rw [e2] at h2
  -- 3
  have h3 := Run.blk (TMC.B.popA 0 (TMC.B.peekA 0 .done) : BB 6) (some false, mk (false :: R) [] A [] [] [])
  have e3 : Blk.run (TMC.B.popA 0 (TMC.B.peekA 0 .done) : BB 6) (some false, mk (false :: R) [] A [] [] []) =
      ((mk R [] A [] [] [] 0).head?, mk R [] A [] [] []) := by
    simp only [TMC.B.popA, TMC.B.peekA, Blk.run]
    refine Prod.ext (by simp [mk, Function.update_apply]) ?_
    funext k; fin_cases k <;> simp [mk, Function.update_apply]
  rw [e3] at h3
  -- 4
  obtain ⟨t4, ht4, h4⟩ := cntL_run (0 : Fin 6) 3 5 (by decide) (by decide) (by decide) C b 0
    (mk R [] A [] [] []) (by simp [mk, hR]) (by simp [mk]) (by simp [mk])
  have e4 : Function.update (Function.update (mk R [] A [] [] []) 0 (false :: C)) 3 (Nat.bits (0 + b)) =
      mk (false :: C) [] A B [] [] := by
    funext k; fin_cases k <;> simp [mk, Function.update_apply, hB]
  rw [e4] at h4
  -- 5
  have h5 := Run.blk (TMC.B.popA 0 (TMC.B.pushC 1 false (TMC.B.peekA 0 .done)) : BB 6)
    (some false, mk (false :: C) [] A B [] [])
  have e5 : Blk.run (TMC.B.popA 0 (TMC.B.pushC 1 false (TMC.B.peekA 0 .done)) : BB 6)
      (some false, mk (false :: C) [] A B [] []) = ((mk C [false] A B [] [] 0).head?, mk C [false] A B [] []) := by
    simp only [TMC.B.popA, TMC.B.pushC, TMC.B.peekA, Blk.run]
    refine Prod.ext (by simp [mk, Function.update_apply]) ?_
    funext k; fin_cases k <;> simp [mk, Function.update_apply]
  rw [e5] at h5
  -- 6, 7
  obtain ⟨t6, ht6, h6⟩ := inL_run (0 : Fin 6) 4 (by decide) C (mk C [false] A B [] []) (by simp [mk])
  have e6 : Function.update (Function.update (mk C [false] A B [] []) 0 []) 4
      ((pairs C).reverse ++ mk C [false] A B [] [] 4) = mk [] [false] A B (pairs C).reverse [] := by
    funext k; fin_cases k <;> simp [mk, Function.update_apply]
  rw [e6] at h6
  have h7 := moveTo_run (4 : Fin 6) [1] (by simp) (by simp) none (mk [] [false] A B (pairs C).reverse [])
  have e7 : moveToS (4 : Fin 6) [1] (mk [] [false] A B (pairs C).reverse []) = mk [] (pairs C ++ [false]) A B [] [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e7] at h7
  -- 8, 9, 10
  have h8 := Run.blk (TMC.B.pushC 1 false (TMC.B.peekA 3 .done) : BB 6) (none, mk [] (pairs C ++ [false]) A B [] [])
  have e8 : Blk.run (TMC.B.pushC 1 false (TMC.B.peekA 3 .done) : BB 6) (none, mk [] (pairs C ++ [false]) A B [] []) =
      ((mk [] (false :: (pairs C ++ [false])) A B [] [] 3).head?, mk [] (false :: (pairs C ++ [false])) A B [] []) := by
    simp only [TMC.B.pushC, TMC.B.peekA, Blk.run]
    refine Prod.ext (by simp [mk, Function.update_apply]) ?_
    funext k; fin_cases k <;> simp [mk, Function.update_apply]
  rw [e8] at h8
  obtain ⟨t9, ht9, h9⟩ := inL_run (3 : Fin 6) 4 (by decide) B (mk [] (false :: (pairs C ++ [false])) A B [] []) (by simp [mk])
  have e9 : Function.update (Function.update (mk [] (false :: (pairs C ++ [false])) A B [] []) 3 []) 4
      ((pairs B).reverse ++ mk [] (false :: (pairs C ++ [false])) A B [] [] 4) =
      mk [] (false :: (pairs C ++ [false])) A [] (pairs B).reverse [] := by
    funext k; fin_cases k <;> simp [mk, Function.update_apply]
  rw [e9] at h9
  have h10 := moveTo_run (4 : Fin 6) [1] (by simp) (by simp) none (mk [] (false :: (pairs C ++ [false])) A [] (pairs B).reverse [])
  have e10 : moveToS (4 : Fin 6) [1] (mk [] (false :: (pairs C ++ [false])) A [] (pairs B).reverse []) =
      mk [] (pairs B ++ false :: (pairs C ++ [false])) A [] [] [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e10] at h10
  -- 11, 12, 13
  have h11 := Run.blk (TMC.B.pushC 1 false (TMC.B.peekA 2 .done) : BB 6) (none, mk [] (pairs B ++ false :: (pairs C ++ [false])) A [] [] [])
  have e11 : Blk.run (TMC.B.pushC 1 false (TMC.B.peekA 2 .done) : BB 6) (none, mk [] (pairs B ++ false :: (pairs C ++ [false])) A [] [] []) =
      ((mk [] (false :: (pairs B ++ false :: (pairs C ++ [false]))) A [] [] [] 2).head?,
        mk [] (false :: (pairs B ++ false :: (pairs C ++ [false]))) A [] [] []) := by
    simp only [TMC.B.pushC, TMC.B.peekA, Blk.run]
    refine Prod.ext (by simp [mk, Function.update_apply]) ?_
    funext k; fin_cases k <;> simp [mk, Function.update_apply]
  rw [e11] at h11
  obtain ⟨t12, ht12, h12⟩ := inL_run (2 : Fin 6) 4 (by decide) A (mk [] (false :: (pairs B ++ false :: (pairs C ++ [false]))) A [] [] []) (by simp [mk])
  have e12 : Function.update (Function.update (mk [] (false :: (pairs B ++ false :: (pairs C ++ [false]))) A [] [] []) 2 []) 4
      ((pairs A).reverse ++ mk [] (false :: (pairs B ++ false :: (pairs C ++ [false]))) A [] [] [] 4) =
      mk [] (false :: (pairs B ++ false :: (pairs C ++ [false]))) [] [] (pairs A).reverse [] := by
    funext k; fin_cases k <;> simp [mk, Function.update_apply]
  rw [e12] at h12
  have h13 := moveTo_run (4 : Fin 6) [1] (by simp) (by simp) none (mk [] (false :: (pairs B ++ false :: (pairs C ++ [false]))) [] [] (pairs A).reverse [])
  have e13 : moveToS (4 : Fin 6) [1] (mk [] (false :: (pairs B ++ false :: (pairs C ++ [false]))) [] [] (pairs A).reverse []) =
      mk [] (pairs A ++ false :: (pairs B ++ false :: (pairs C ++ [false]))) [] [] [] [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e13] at h13
  refine ⟨_, ?_, Run.seq h1 (Run.seq h2 (Run.seq h3 (Run.seq h4 (Run.seq h5 (Run.seq h6 (Run.seq h7
    (Run.seq h8 (Run.seq h9 (Run.seq h10 (Run.seq h11 (Run.seq h12 h13)))))))))))⟩
  have la := length_bits_le a
  have lb := length_bits_le b
  have pa : (pairs A).length = 2 * A.length := length_pairs _
  have pb : (pairs B).length = 2 * B.length := length_pairs _
  have pc : (pairs C).length = 2 * C.length := length_pairs _
  simp only [Nat.zero_add] at ht2 ht4
  simp [mk] at ht6 ht9 ht12 ⊢
  rw [← hA] at la; rw [← hB] at lb
  omega

theorem eIn_polyTime : PEqualNP.Library.ComputableInPolyTime EU E3c (fun p => p) := by
  refine computableInPolyTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ eP 0 1 none
    (Equiv.refl _) (Equiv.refl _) (Polynomial.C 10 * Polynomial.X ^ 2 + Polynomial.C 20 * Polynomial.X + Polynomial.C 30)
    (fun p => ?_)
  obtain ⟨t, ht, hr⟩ := eP_run p.1 p.2.1 (Nat.bits p.2.2)
  simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1]
  refine ⟨t, ?_, by simpa [encodeNat, pairs] using hr⟩
  simp
  nlinarith

/-! ### the bridge -/

/-- **Bridge**: a calculator program computing `f (a, b, c)` on top of the stack gives a
polynomial-time machine from `true^a false true^b false (Nat.bits c)` to `Nat.bits (f (a, b, c))`. -/
theorem ofCalc {f : ℕ × ℕ × ℕ → ℕ}
    (h : PEqualNP.Library.ComputableInPolyTime TMC.Pipeline.E4 TMC.Pipeline.E2
      (fun p => (f (p.1, p.2.1, p.2.2.1), p.2.2.2))) :
    PEqualNP.Library.ComputableInPolyTime EU Nat.bits f := by
  have h' : PEqualNP.Library.ComputableInPolyTime E3c encodeNat f :=
    TMC.Pipeline.retype E3c encodeNat f (fun p => (p.1, p.2.1, p.2.2, []))
      (fun p => by simp [E3c]) (fun p => by simp) h
  have h2 := TMC.Pipeline.comp (TMC.Pipeline.comp eIn_polyTime h') bitsOut_polyTime
  exact h2

/-- Example: `(n, j, t) ↦ n * t + j` in the oblivious-tableau input format. -/
theorem demoE : PEqualNP.Library.ComputableInPolyTime EU Nat.bits (fun p => p.1 * p.2.2 + p.2.1) := by
  refine ofCalc ?_
  -- stack (n, j, t, r): rot → (j, t, n, r); rot → (t, n, j, r); mul → (t*n, j, r); add
  have h := TMC.Pipeline.comp (TMC.Pipeline.comp (TMC.Pipeline.comp TMC.Stack.rotR_polyTime TMC.Stack.rotR_polyTime)
    TMC.Pipeline.mul4) TMC.Calc.addR_polyTime
  refine TMC.Pipeline.retype _ _ _ id (fun _ => rfl) (fun p => ?_) h
  simp [Nat.mul_comm]

/-! ### `encodePair` inputs -/

/-- Any bit list `x ↦ pairs x ++ [false]` (self-delimiting form). -/
theorem rawIn_polyTime : PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
    (fun x => pairs x ++ [false]) := by
  refine computableInPolyTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ inP 0 1 none
    (Equiv.refl _) (Equiv.refl _) (Polynomial.C 6 * Polynomial.X + Polynomial.C 5) (fun x => ?_)
  obtain ⟨t, ht, hr⟩ := inP_run x
  simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1]
  exact ⟨t, by simp; omega, hr⟩

/-- **encodePair to Bool**: `(x, y) ↦ pairs x ++ false :: y`, after which every TMC machine applies. -/
theorem pairIn_polyTime : PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
    (fun x : List Bool => x) (fun p : List Bool × List Bool => pairs p.1 ++ false :: p.2) := by
  have h := PEqualNP.Library.Machines.cpt_comp (PEqualNP.Library.Machines.cpt_first rawIn_polyTime)
    PEqualNP.Library.Machines.cpt_append
  refine TMC.Pipeline.retype _ _ _ id (fun _ => rfl) (fun p => ?_) h
  simp

end TMC.Bridge

#print axioms TMC.Bridge.bitsOut_polyTime
#print axioms TMC.Bridge.bitsIn_polyTime
#print axioms TMC.Bridge.eIn_polyTime
#print axioms TMC.Bridge.ofCalc
#print axioms TMC.Bridge.demoE
#print axioms TMC.Bridge.pairIn_polyTime
end


-- ==== PEqualNP.TMC.Pad
section

/-! # Fixed-length output: `padTo I A = (A ++ falses).take I.length`

`idx`-style machines must return a bit string of an exact length whose little-endian value is
an index. `padTo I A` has length `I.length`, and keeps the value of `A` when `A.length ≤ I.length`.
-/

namespace TMC.Pad
open TMC Prog TMC.Add TMC.ZipNat TMC.Conv TMC.Bridge PEqualNP.CircuitLowerBounds

def padTo (I A : List Bool) : List Bool := (A ++ List.replicate I.length false).take I.length

theorem length_padTo (I A : List Bool) : (padTo I A).length = I.length := by
  simp [padTo]

theorem padTo_of_le (I A : List Bool) (h : A.length ≤ I.length) :
    padTo I A = A ++ List.replicate (I.length - A.length) false := by
  simp only [padTo, List.take_append, List.take_of_length_le h, List.take_replicate]
  congr 2; omega

theorem take_rep_succ (A : List Bool) (n : ℕ) :
    (A ++ List.replicate (n + 1) false).take n = (A ++ List.replicate n false).take n := by
  simp only [List.take_append, List.take_replicate]
  congr 2; omega

theorem padTo_cons (x : Bool) (I A : List Bool) :
    padTo (x :: I) A = A.head?.getD false :: padTo I A.tail := by
  cases A with
  | nil => simp [padTo, List.replicate_succ]
  | cons y A =>
    simp only [padTo, List.length_cons, List.cons_append, List.take_succ_cons, List.head?_cons,
      Option.getD_some, List.tail_cons]
    rw [take_rep_succ]

variable {n : ℕ}

def padB (a c d : Fin n) : BB n :=
  TMC.B.popA a (TMC.B.popA c (TMC.B.pushA d (TMC.B.peekA a .done)))

theorem padL_run (a c d : Fin n) (hac : a ≠ c) (had : a ≠ d) (hcd : c ≠ d) :
    ∀ (I A : List Bool) (S : BS n), S a = I → S c = A →
    ∃ t, t ≤ 2 * I.length + 1 ∧
      Run (.whil full (.blk (padB a c d)) : BP n) ((S a).head?, S)
        (none, Function.update (Function.update (Function.update S a []) c (A.drop I.length)) d
          ((padTo I A).reverse ++ S d)) t
  | [], A, S, h, hA => ⟨1, le_refl _, by
      refine Run.reto (Run.whil_f (by simp [h, full])) ?_
      rw [h]
      simp only [List.head?_nil, List.length_nil, List.drop_zero, padTo, List.take_zero,
        List.reverse_nil, List.nil_append]
      rw [upd_self_of S a [] h, upd_self_of S c A hA, Function.update_eq_self]⟩
  | x :: I, A, S, h, hA => by
      let S' := Function.update (Function.update (Function.update S a I) c A.tail) d
        (A.head?.getD false :: S d)
      obtain ⟨t', ht', hr⟩ := padL_run a c d hac had hcd I A.tail S'
        (by simp [S', Function.update_apply, hac, had]) (by simp [S', Function.update_apply, hcd])
      refine ⟨1 + t' + 1, by simp; omega, ?_⟩
      have hb : Blk.run (padB a c d) ((S a).head?, S) = ((S' a).head?, S') := by
        simp only [padB, TMC.B.popA, TMC.B.pushA, TMC.B.peekA, Blk.run, h]
        congr 1
        · simp [S', Function.update_apply, hac, had]
        · funext k; simp only [S', Function.update_apply]
          split_ifs <;> simp_all
      have e : Function.update (Function.update (Function.update S' a []) c (A.tail.drop I.length)) d
            ((padTo I A.tail).reverse ++ S' d) =
          Function.update (Function.update (Function.update S a []) c (A.drop (x :: I).length)) d
            ((padTo (x :: I) A).reverse ++ S d) := by
        rw [padTo_cons]
        funext k; simp only [S', Function.update_apply]
        split_ifs <;> simp_all [List.drop_tail, Nat.add_comm]
      rw [← e]
      exact Run.whil_t (by simp [h, full]) (hb ▸ Run.blk _ _) hr

def padP : BP 6 :=
  .seq (.blk (TMC.B.peekA 0 .done)) (.seq (.whil (accSat id) (.blk (outB 0 2)))
  (.seq (.blk (TMC.B.popA 0 .done)) (.seq (moveTo 2 [3])
  (.seq (.blk (TMC.B.peekA 0 .done)) (.seq (.whil full (.blk (padB 0 3 4)))
  (.seq (moveTo 3 []) (moveTo 4 [1])))))))

theorem padP_run (A I : List Bool) : ∃ t, t ≤ 8 * A.length + 4 * I.length + 14 ∧
    Run padP (none, mk (pairs A ++ false :: I) [] [] [] [] []) (none, mk [] (padTo I A) [] [] [] []) t := by
  have h1 := Run.blk (TMC.B.peekA 0 .done : BB 6) (none, mk (pairs A ++ false :: I) [] [] [] [] [])
  have e1 : Blk.run (TMC.B.peekA 0 .done : BB 6) (none, mk (pairs A ++ false :: I) [] [] [] [] []) =
      ((mk (pairs A ++ false :: I) [] [] [] [] [] 0).head?, mk (pairs A ++ false :: I) [] [] [] [] []) := by
    simp [TMC.B.peekA, Blk.run]
  rw [e1] at h1
  obtain ⟨t2, ht2, h2⟩ := outL_run (0 : Fin 6) 2 (by decide) I A (mk (pairs A ++ false :: I) [] [] [] [] []) (by simp [mk])
  have e2 : Function.update (Function.update (mk (pairs A ++ false :: I) [] [] [] [] []) 0 (false :: I)) 2
      (A.reverse ++ mk (pairs A ++ false :: I) [] [] [] [] [] 2) = mk (false :: I) [] A.reverse [] [] [] := by
    funext k; fin_cases k <;> simp [mk, Function.update_apply]
  rw [e2] at h2
  have h3 := Run.blk (TMC.B.popA 0 .done : BB 6) (some false, mk (false :: I) [] A.reverse [] [] [])
  have e3 : Blk.run (TMC.B.popA 0 .done : BB 6) (some false, mk (false :: I) [] A.reverse [] [] []) =
      (some false, mk I [] A.reverse [] [] []) := by
    simp only [TMC.B.popA, Blk.run]
    refine Prod.ext (by simp [mk]) ?_
    funext k; fin_cases k <;> simp [mk, Function.update_apply]
  rw [e3] at h3
  have h4 := moveTo_run (2 : Fin 6) [3] (by simp) (by simp) (some false) (mk I [] A.reverse [] [] [])
  have e4 : moveToS (2 : Fin 6) [3] (mk I [] A.reverse [] [] []) = mk I [] [] A [] [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e4] at h4
  have h5 := Run.blk (TMC.B.peekA 0 .done : BB 6) (none, mk I [] [] A [] [])
  have e5 : Blk.run (TMC.B.peekA 0 .done : BB 6) (none, mk I [] [] A [] []) =
      ((mk I [] [] A [] [] 0).head?, mk I [] [] A [] []) := by
    simp [TMC.B.peekA, Blk.run]
  rw [e5] at h5
  obtain ⟨t6, ht6, h6⟩ := padL_run (0 : Fin 6) 3 4 (by decide) (by decide) (by decide) I A
    (mk I [] [] A [] []) (by simp [mk]) (by simp [mk])
  have e6 : Function.update (Function.update (Function.update (mk I [] [] A [] []) 0 []) 3 (A.drop I.length)) 4
      ((padTo I A).reverse ++ mk I [] [] A [] [] 4) = mk [] [] [] (A.drop I.length) (padTo I A).reverse [] := by
    funext k; fin_cases k <;> simp [mk, Function.update_apply]
  rw [e6] at h6
  have h7 := moveTo_run (3 : Fin 6) [] (by simp) (by simp) none (mk [] [] [] (A.drop I.length) (padTo I A).reverse [])
  have e7 : moveToS (3 : Fin 6) [] (mk [] [] [] (A.drop I.length) (padTo I A).reverse []) =
      mk [] [] [] [] (padTo I A).reverse [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e7] at h7
  have h8 := moveTo_run (4 : Fin 6) [1] (by simp) (by simp) none (mk [] [] [] [] (padTo I A).reverse [])
  have e8 : moveToS (4 : Fin 6) [1] (mk [] [] [] [] (padTo I A).reverse []) = mk [] (padTo I A) [] [] [] [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e8] at h8
  refine ⟨_, ?_, Run.seq h1 (Run.seq h2 (Run.seq h3 (Run.seq h4 (Run.seq h5 (Run.seq h6 (Run.seq h7 h8))))))⟩
  have l1 := length_padTo I A
  simp [mk, l1] at ht6 ⊢
  omega

/-- Padding, on the self-delimiting Bool form `pairs A ++ false :: I`. -/
theorem padB_polyTime : PEqualNP.Library.ComputableInPolyTime
    (fun p : List Bool × List Bool => pairs p.1 ++ false :: p.2) (fun x : List Bool => x)
    (fun p => padTo p.2 p.1) := by
  refine computableInPolyTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ padP 0 1 none
    (Equiv.refl _) (Equiv.refl _) (Polynomial.C 8 * Polynomial.X + Polynomial.C 15) (fun p => ?_)
  obtain ⟨t, ht, hr⟩ := padP_run p.1 p.2
  simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1]
  refine ⟨t, ?_, hr⟩
  have : (pairs p.1).length = 2 * p.1.length := length_pairs _
  simp; omega

/-- **Padding on `encodePair`**: `(A, I) ↦ padTo I A`, length `I.length`. -/
theorem pad_polyTime : PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
    (fun x : List Bool => x) (fun p : List Bool × List Bool => padTo p.2 p.1) :=
  TMC.Pipeline.comp
    (TMC.Pipeline.retype PEqualNP.Library.encodePair (fun p : List Bool × List Bool => pairs p.1 ++ false :: p.2)
      (fun p => p) id (fun _ => rfl) (fun _ => rfl) pairIn_polyTime) padB_polyTime

/-! ### values (the little-endian `ν` of the succinct-tableau rows) -/

def nu (l : List Bool) : ℕ := l.foldr (fun bit acc => 2 * acc + if bit = true then 1 else 0) 0

theorem nu_replicate_false (k : ℕ) : nu (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [nu, List.replicate_succ] at ih ⊢; exact ih

theorem nu_append_false (A : List Bool) (k : ℕ) : nu (A ++ List.replicate k false) = nu A := by
  induction A with
  | nil => simpa [nu] using nu_replicate_false k
  | cons x A ih => simp only [nu, List.cons_append, List.foldr_cons] at ih ⊢; rw [ih]

theorem nu_padTo (I A : List Bool) (h : A.length ≤ I.length) : nu (padTo I A) = nu A := by
  rw [padTo_of_le _ _ h, nu_append_false]

theorem nu_bits (m : ℕ) : nu (Nat.bits m) = m := by
  induction m using Nat.binaryRec with
  | zero => simp [nu]
  | bit b k ih =>
    rcases Nat.eq_zero_or_pos (Nat.bit b k) with h0 | hpos
    · rw [h0]; simp [nu]
    · rw [Nat.bits_append_bit _ _ (fun hk => by subst hk; cases b <;> simp_all [Nat.bit])]
      simp only [nu, List.foldr_cons] at ih ⊢
      rw [ih]; cases b <;> simp [Nat.bit] <;> omega

/-- The index form used by `idx`: `Nat.bits m` padded to the length of `I` has value `m`
whenever it fits. -/
theorem nu_padTo_bits (I : List Bool) (m : ℕ) (h : (Nat.bits m).length ≤ I.length) :
    nu (padTo I (Nat.bits m)) = m := by
  rw [nu_padTo _ _ h, nu_bits]

end TMC.Pad

#print axioms TMC.Pad.pad_polyTime
#print axioms TMC.Pad.nu_padTo_bits
end


-- ==== PEqualNP.Library.Machines.FirstG
section

/-!
# Running a machine on the first component of a pair, any alphabets

Helper module (proofs only, no statement may use it).

A pair of a list over `A` and a list over `C` is written over `A ⊕ C`: the first list tagged
`Sum.inl`, then the second tagged `Sum.inr`. For a machine `M` computing `f` from strings over
`A` to strings over `B`, `firstM M e₀ e₁` computes `(a, w) ↦ (f a, w)`. It has the stacks of `M`
and five more: the input `I`, a store `W` for the second component, temporary stacks `TA` and
`TB`, and the output `O`.

1. `l1`: empty `I`; first components go to `TA`, second components to `W` (both reversed).
2. `l2`: move `TA` to the input stack of `M` (order restored).
3. run `M`, whose statements never touch the five extra stacks.
4. `l3`: move `W` to `O`, tagged as second components (order restored).
5. `l4`: move the output of `M` to `TB`. `l5`: move `TB` to `O`, tagged as first components.

A push needs a total function from the internal state to the symbol pushed, so the alphabets
are asked to be inhabited; the default symbols are never written.
-/

namespace PEqualNP.Library.Machines.Gen

open Turing PEqualNP.Library.Machines

/-- The pair of two lists, over the sum alphabet. -/
def gpair {A C : Type} (p : List A × List C) : List (A ⊕ C) :=
  p.1.map Sum.inl ++ p.2.map Sum.inr

/-- The five extra stacks. -/
inductive FX
  | I | W | TA | TB | O
  deriving DecidableEq

instance : Fintype FX :=
  Fintype.ofList [FX.I, FX.W, FX.TA, FX.TB, FX.O] (fun x => by cases x <;> simp)

/-- The five extra labels. -/
inductive FL
  | l1 | l2 | l3 | l4 | l5
  deriving DecidableEq

instance : Fintype FL :=
  Fintype.ofList [FL.l1, FL.l2, FL.l3, FL.l4, FL.l5] (fun x => by cases x <;> simp)

variable (M : FinTM2) (A B C : Type)

/-- Stack alphabets of the composite. -/
@[reducible] def FstΓ : M.K ⊕ FX → Type
  | Sum.inl k => M.Γ k
  | Sum.inr FX.I => A ⊕ C
  | Sum.inr FX.W => C
  | Sum.inr FX.TA => A
  | Sum.inr FX.TB => B
  | Sum.inr FX.O => B ⊕ C

/-- Labels of the composite. -/
abbrev FstΛ : Type := M.Λ ⊕ FL

/-- Internal state of the composite: that of `M` and one symbol in transit. -/
abbrev Fstσ : Type := M.σ × Option (A ⊕ B ⊕ C)

variable {A B C}

/-- The symbol in transit, read as a symbol of `A`. -/
def getA [Inhabited A] : Option (A ⊕ B ⊕ C) → A
  | some (Sum.inl a) => a
  | _ => default

/-- The symbol in transit, read as a symbol of `B`. -/
def getB [Inhabited B] : Option (A ⊕ B ⊕ C) → B
  | some (Sum.inr (Sum.inl b)) => b
  | _ => default

/-- The symbol in transit, read as a symbol of `C`. -/
def getC [Inhabited C] : Option (A ⊕ B ⊕ C) → C
  | some (Sum.inr (Sum.inr c)) => c
  | _ => default

/-- Whether the symbol in transit is a symbol of `A`. -/
def isA : Option (A ⊕ B ⊕ C) → Bool
  | some (Sum.inl _) => true
  | _ => false

/-- An input symbol as a symbol in transit. -/
def ofI : A ⊕ C → A ⊕ B ⊕ C
  | Sum.inl a => Sum.inl a
  | Sum.inr c => Sum.inr (Sum.inr c)

variable {M}
variable (A B C)

/-- A statement of `M` inside the composite. Halting becomes a jump to `l3`. -/
def trF : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (FstΓ M A B C) (FstΛ M) (Fstσ M A B C)
  | .push k f q => .push (Sum.inl k) (fun s => f s.1) (trF q)
  | .peek k f q => .peek (Sum.inl k) (fun s o => (f s.1 o, s.2)) (trF q)
  | .pop k f q => .pop (Sum.inl k) (fun s o => (f s.1 o, s.2)) (trF q)
  | .load a q => .load (fun s => (a s.1, s.2)) (trF q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (trF q₁) (trF q₂)
  | .goto f => .goto (fun s => Sum.inl (f s.1))
  | .halt => .goto (fun _ => Sum.inr FL.l3)

variable (M) {A B}
variable [Inhabited A] [Inhabited B] [Inhabited C]

/-- The program of the composite. -/
def firstProg (e₀ : A → M.Γ M.k₀) (e₁ : M.Γ M.k₁ → B) :
    FstΛ M → TM2.Stmt (FstΓ M A B C) (FstΛ M) (Fstσ M A B C)
  | Sum.inl l => trF A B C (M.m l)
  | Sum.inr FL.l1 =>
    .pop (Sum.inr FX.I) (fun s o => (s.1, o.map ofI))
      (.branch (fun s => s.2.isSome)
        (.branch (fun s => isA s.2)
          (.push (Sum.inr FX.TA) (fun s => getA s.2) (.goto fun _ => Sum.inr FL.l1))
          (.push (Sum.inr FX.W) (fun s => getC s.2) (.goto fun _ => Sum.inr FL.l1)))
        (.goto fun _ => Sum.inr FL.l2))
  | Sum.inr FL.l2 =>
    .pop (Sum.inr FX.TA) (fun s o => (s.1, o.map Sum.inl))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inl M.k₀) (fun s => e₀ (getA s.2)) (.goto fun _ => Sum.inr FL.l2))
        (.goto fun _ => Sum.inl M.main))
  | Sum.inr FL.l3 =>
    .pop (Sum.inr FX.W) (fun s o => (s.1, o.map fun c => Sum.inr (Sum.inr c)))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inr FX.O) (fun s => Sum.inr (getC s.2)) (.goto fun _ => Sum.inr FL.l3))
        (.goto fun _ => Sum.inr FL.l4))
  | Sum.inr FL.l4 =>
    .pop (Sum.inl M.k₁) (fun s o => (s.1, o.map fun y => Sum.inr (Sum.inl (e₁ y))))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inr FX.TB) (fun s => getB s.2) (.goto fun _ => Sum.inr FL.l4))
        (.goto fun _ => Sum.inr FL.l5))
  | Sum.inr FL.l5 =>
    .pop (Sum.inr FX.TB) (fun s o => (s.1, o.map fun b => Sum.inr (Sum.inl b)))
      (.branch (fun s => s.2.isSome)
        (.push (Sum.inr FX.O) (fun s => Sum.inl (getB s.2)) (.goto fun _ => Sum.inr FL.l5))
        .halt)

/-- The composite machine. -/
def firstM [Fintype A] [Fintype B] [Fintype C] (e₀ : A → M.Γ M.k₀) (e₁ : M.Γ M.k₁ → B) :
    FinTM2 :=
  haveI := M.kFin
  haveI := M.ΛFin
  haveI := M.σFin
  { K := M.K ⊕ FX
    k₀ := Sum.inr FX.I
    k₁ := Sum.inr FX.O
    Γ := FstΓ M A B C
    Λ := FstΛ M
    main := Sum.inr FL.l1
    σ := Fstσ M A B C
    initialState := (M.initialState, none)
    Γk₀Fin := inferInstanceAs (Fintype (A ⊕ C))
    m := firstProg M C e₀ e₁ }

omit [Inhabited A] [Inhabited B] [Inhabited C]
variable {M} {C}

/-- All stacks of the composite: those of `M`, then `I`, `W`, `TA`, `TB`, `O`. -/
def fstk (S : ∀ k, List (M.Γ k)) (i : List (A ⊕ C)) (w : List C) (ta : List A) (tb : List B)
    (o : List (B ⊕ C)) : ∀ k, List (FstΓ M A B C k)
  | Sum.inl k => S k
  | Sum.inr FX.I => i
  | Sum.inr FX.W => w
  | Sum.inr FX.TA => ta
  | Sum.inr FX.TB => tb
  | Sum.inr FX.O => o

section fstk

variable (S : ∀ k, List (M.Γ k)) (i : List (A ⊕ C)) (w : List C) (ta : List A) (tb : List B)
  (o : List (B ⊕ C))

@[simp] theorem fstk_M (k : M.K) : fstk S i w ta tb o (Sum.inl k) = S k := rfl
@[simp] theorem fstk_I : fstk S i w ta tb o (Sum.inr FX.I) = i := rfl
@[simp] theorem fstk_W : fstk S i w ta tb o (Sum.inr FX.W) = w := rfl
@[simp] theorem fstk_TA : fstk S i w ta tb o (Sum.inr FX.TA) = ta := rfl
@[simp] theorem fstk_TB : fstk S i w ta tb o (Sum.inr FX.TB) = tb := rfl
@[simp] theorem fstk_O : fstk S i w ta tb o (Sum.inr FX.O) = o := rfl

theorem fstk_set_M (k : M.K) (x : List (M.Γ k)) :
    Function.update (fstk S i w ta tb o) (Sum.inl k) x =
      fstk (Function.update S k x) i w ta tb o := by
  funext j
  rcases j with j | j
  · by_cases h : j = k
    · subst h
      rw [Function.update_self]
      show x = Function.update S j x j
      rw [Function.update_self]
    · rw [Function.update_of_ne (by simpa using h)]
      show S j = Function.update S k x j
      rw [Function.update_of_ne h]
  · rw [Function.update_of_ne (by simp)]; cases j <;> rfl

theorem fstk_set_I (i' : List (A ⊕ C)) :
    Function.update (fstk S i w ta tb o) (Sum.inr FX.I) i' = fstk S i' w ta tb o := by
  funext j
  rcases j with j | (_ | _ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
  all_goals rw [Function.update_of_ne (by simp)]; rfl

theorem fstk_set_W (w' : List C) :
    Function.update (fstk S i w ta tb o) (Sum.inr FX.W) w' = fstk S i w' ta tb o := by
  funext j
  rcases j with j | (_ | _ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
  all_goals rw [Function.update_of_ne (by simp)]; rfl

theorem fstk_set_TA (ta' : List A) :
    Function.update (fstk S i w ta tb o) (Sum.inr FX.TA) ta' = fstk S i w ta' tb o := by
  funext j
  rcases j with j | (_ | _ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
  all_goals rw [Function.update_of_ne (by simp)]; rfl

theorem fstk_set_TB (tb' : List B) :
    Function.update (fstk S i w ta tb o) (Sum.inr FX.TB) tb' = fstk S i w ta tb' o := by
  funext j
  rcases j with j | (_ | _ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl

theorem fstk_set_O (o' : List (B ⊕ C)) :
    Function.update (fstk S i w ta tb o) (Sum.inr FX.O) o' = fstk S i w ta tb o' := by
  funext j
  rcases j with j | (_ | _ | _ | _ | _)
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_self]; rfl

end fstk

variable (M A B C) in
/-- Configurations of the composite. -/
abbrev FCfg : Type := TM2.Cfg (FstΓ M A B C) (FstΛ M) (Fstσ M A B C)

/-- A configuration of `M` inside the composite; a halted `M` stands at `l3`. -/
def embF (b : Option (A ⊕ B ⊕ C)) (i : List (A ⊕ C)) (w : List C) (ta : List A) (tb : List B)
    (o : List (B ⊕ C)) (c : TM2.Cfg M.Γ M.Λ M.σ) : FCfg M A B C :=
  ⟨some (c.l.elim (Sum.inr FL.l3) Sum.inl), (c.var, b), fstk c.stk i w ta tb o⟩

theorem simF (b : Option (A ⊕ B ⊕ C)) (i : List (A ⊕ C)) (w : List C) (ta : List A)
    (tb : List B) (o : List (B ⊕ C)) (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ)
    (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (trF A B C q) ((v, b) : Fstσ M A B C) (fstk S i w ta tb o) =
      embF b i w ta tb o (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    have := ih v (Function.update S k (f v :: S k))
    rw [← fstk_set_M] at this
    exact this
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
    have := ih (f v (S k).head?) (Function.update S k (S k).tail)
    rw [← fstk_set_M] at this
    exact this
  | load a q ih => exact ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [trF, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => rfl
  | halt => rfl

theorem stepF [Inhabited A] [Inhabited B] [Inhabited C] (e₀ : A → M.Γ M.k₀)
    (e₁ : M.Γ M.k₁ → B) (b : Option (A ⊕ B ⊕ C)) (i : List (A ⊕ C)) (w : List C)
    (ta : List A) (tb : List B) (o : List (B ⊕ C))
    (c c' : TM2.Cfg M.Γ M.Λ M.σ) (h : TM2.step M.m c = some c') :
    TM2.step (firstProg M C e₀ e₁) (embF b i w ta tb o c) = some (embF b i w ta tb o c') := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => simp [TM2.step] at h
  | some l =>
    simp only [TM2.step, Option.some.injEq] at h
    subst h
    exact congrArg some (simF b i w ta tb o (M.m l) v S)

end PEqualNP.Library.Machines.Gen
end


-- ==== PEqualNP.Library.Machines.FirstGRun
section

/-!
# The run of the first-component machine over any alphabets

Helper module (proofs only, no statement may use it). Five loops and the run of `M` in between,
then the time bound: the output of `M` is at most the input plus `maxPush M` per step. The
result is that running a polynomial-time function on the first component of a pair is
polynomial time, for any encodings of the first component.
-/

namespace PEqualNP.Library.Machines.Gen

open Turing PEqualNP.Library.Machines

theorem iter_trans {σ : Type} (f : σ → Option σ) {a b : ℕ} {x y z : σ}
    (h₁ : (flip bind f)^[a] (some x) = some y) (h₂ : (flip bind f)^[b] (some y) = some z) :
    (flip bind f)^[b + a] (some x) = some z := by
  rw [Function.iterate_add_apply, h₁, h₂]

variable {M : FinTM2} {A B C : Type} [Inhabited A] [Inhabited B] [Inhabited C]
  (e₀ : A → M.Γ M.k₀) (e₁ : M.Γ M.k₁ → B)

variable (v : M.σ) (S : ∀ k, List (M.Γ k)) (w : List C) (o : List (B ⊕ C))

/-! ### `l1`: split the input -/

theorem f1_inl (b : Option (A ⊕ B ⊕ C)) (a : A) (i : List (A ⊕ C)) (t : List A)
    (tb : List B) :
    TM2.step (firstProg M C e₀ e₁)
        (⟨some (Sum.inr FL.l1), (v, b), fstk S (Sum.inl a :: i) w t tb o⟩ : FCfg M A B C) =
      some ⟨some (Sum.inr FL.l1), (v, some (Sum.inl a)), fstk S i w (a :: t) tb o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_I, fstk_set_TA, isA, getA, ofI]

theorem f1_inr (b : Option (A ⊕ B ⊕ C)) (a : C) (i : List (A ⊕ C)) (t : List A)
    (tb : List B) :
    TM2.step (firstProg M C e₀ e₁)
        (⟨some (Sum.inr FL.l1), (v, b), fstk S (Sum.inr a :: i) w t tb o⟩ : FCfg M A B C) =
      some ⟨some (Sum.inr FL.l1), (v, some (Sum.inr (Sum.inr a))),
        fstk S i (a :: w) t tb o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_I, fstk_set_W, isA, getC, ofI]

theorem f1_nil (b : Option (A ⊕ B ⊕ C)) (t : List A) (tb : List B) :
    TM2.step (firstProg M C e₀ e₁)
        (⟨some (Sum.inr FL.l1), (v, b), fstk S [] w t tb o⟩ : FCfg M A B C) =
      some ⟨some (Sum.inr FL.l2), (v, none), fstk S [] w t tb o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_I]

theorem loop1 (tb : List B) : ∀ (i : List (A ⊕ C)) (w : List C) (t : List A)
    (b : Option (A ⊕ B ⊕ C)),
    (flip bind (TM2.step (firstProg M C e₀ e₁)))^[i.length + 1]
        (some (⟨some (Sum.inr FL.l1), (v, b), fstk S i w t tb o⟩ : FCfg M A B C)) =
      some ⟨some (Sum.inr FL.l2), (v, none),
        fstk S [] ((i.filterMap Sum.getRight?).reverse ++ w)
          ((i.filterMap Sum.getLeft?).reverse ++ t) tb o⟩ := by
  intro i
  induction i with
  | nil => intro w t b; exact f1_nil e₀ e₁ v S w o b t tb
  | cons x i ih =>
    intro w t b
    rw [List.length_cons, Function.iterate_succ_apply]
    cases x with
    | inl a =>
      have e : flip bind (TM2.step (firstProg M C e₀ e₁))
          (some (⟨some (Sum.inr FL.l1), (v, b), fstk S (Sum.inl a :: i) w t tb o⟩ :
            FCfg M A B C)) =
          some ⟨some (Sum.inr FL.l1), (v, some (Sum.inl a)), fstk S i w (a :: t) tb o⟩ :=
        f1_inl e₀ e₁ v S w o b a i t tb
      rw [e, ih]; simp [List.filterMap_cons]
    | inr a =>
      have e : flip bind (TM2.step (firstProg M C e₀ e₁))
          (some (⟨some (Sum.inr FL.l1), (v, b), fstk S (Sum.inr a :: i) w t tb o⟩ :
            FCfg M A B C)) =
          some ⟨some (Sum.inr FL.l1), (v, some (Sum.inr (Sum.inr a))),
            fstk S i (a :: w) t tb o⟩ :=
        f1_inr e₀ e₁ v S w o b a i t tb
      rw [e, ih]; simp [List.filterMap_cons]

/-! ### `l2`: load the input stack of `M` -/

theorem f2_cons (b : Option (A ⊕ B ⊕ C)) (a : A) (t : List A) (tb : List B) :
    TM2.step (firstProg M C e₀ e₁)
        (⟨some (Sum.inr FL.l2), (v, b), fstk S [] w (a :: t) tb o⟩ : FCfg M A B C) =
      some ⟨some (Sum.inr FL.l2), (v, some (Sum.inl a)),
        fstk (Function.update S M.k₀ (e₀ a :: S M.k₀)) [] w t tb o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_TA, fstk_set_M, getA]

theorem f2_nil (b : Option (A ⊕ B ⊕ C)) (tb : List B) :
    TM2.step (firstProg M C e₀ e₁)
        (⟨some (Sum.inr FL.l2), (v, b), fstk S [] w [] tb o⟩ : FCfg M A B C) =
      some ⟨some (Sum.inl M.main), (v, none), fstk S [] w [] tb o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_TA]

theorem loop2 (tb : List B) : ∀ (t : List A) (S : ∀ k, List (M.Γ k))
    (b : Option (A ⊕ B ⊕ C)),
    (flip bind (TM2.step (firstProg M C e₀ e₁)))^[t.length + 1]
        (some (⟨some (Sum.inr FL.l2), (v, b), fstk S [] w t tb o⟩ : FCfg M A B C)) =
      some ⟨some (Sum.inl M.main), (v, none),
        fstk (Function.update S M.k₀ (t.reverse.map e₀ ++ S M.k₀)) [] w [] tb o⟩ := by
  intro t
  induction t with
  | nil =>
    intro S b
    have : Function.update S M.k₀ (([] : List A).reverse.map e₀ ++ S M.k₀) = S := by simp
    rw [this]
    exact f2_nil e₀ e₁ v S w o b tb
  | cons a t ih =>
    intro S b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (firstProg M C e₀ e₁))
        (some (⟨some (Sum.inr FL.l2), (v, b), fstk S [] w (a :: t) tb o⟩ : FCfg M A B C)) =
        some ⟨some (Sum.inr FL.l2), (v, some (Sum.inl a)),
          fstk (Function.update S M.k₀ (e₀ a :: S M.k₀)) [] w t tb o⟩ :=
      f2_cons e₀ e₁ v S w o b a t tb
    rw [e, ih]; simp

/-! ### `l3`: the second component goes to the output -/

theorem f3_cons (b : Option (A ⊕ B ⊕ C)) (a : C) (w : List C) (ta : List A) (tb : List B) :
    TM2.step (firstProg M C e₀ e₁)
        (⟨some (Sum.inr FL.l3), (v, b), fstk S [] (a :: w) ta tb o⟩ : FCfg M A B C) =
      some ⟨some (Sum.inr FL.l3), (v, some (Sum.inr (Sum.inr a))),
        fstk S [] w ta tb (Sum.inr a :: o)⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_W, fstk_set_O, getC]

theorem f3_nil (b : Option (A ⊕ B ⊕ C)) (ta : List A) (tb : List B) :
    TM2.step (firstProg M C e₀ e₁)
        (⟨some (Sum.inr FL.l3), (v, b), fstk S [] [] ta tb o⟩ : FCfg M A B C) =
      some ⟨some (Sum.inr FL.l4), (v, none), fstk S [] [] ta tb o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_W]

theorem loop3 (ta : List A) (tb : List B) : ∀ (w : List C) (o : List (B ⊕ C))
    (b : Option (A ⊕ B ⊕ C)),
    (flip bind (TM2.step (firstProg M C e₀ e₁)))^[w.length + 1]
        (some (⟨some (Sum.inr FL.l3), (v, b), fstk S [] w ta tb o⟩ : FCfg M A B C)) =
      some ⟨some (Sum.inr FL.l4), (v, none),
        fstk S [] [] ta tb (w.reverse.map Sum.inr ++ o)⟩ := by
  intro w
  induction w with
  | nil => intro o b; exact f3_nil e₀ e₁ v S o b ta tb
  | cons a w ih =>
    intro o b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (firstProg M C e₀ e₁))
        (some (⟨some (Sum.inr FL.l3), (v, b), fstk S [] (a :: w) ta tb o⟩ : FCfg M A B C)) =
        some ⟨some (Sum.inr FL.l3), (v, some (Sum.inr (Sum.inr a))),
          fstk S [] w ta tb (Sum.inr a :: o)⟩ :=
      f3_cons e₀ e₁ v S o b a w ta tb
    rw [e, ih]; simp

/-! ### `l4`: the output of `M` goes to the temporary stack -/

theorem f4_cons (b : Option (A ⊕ B ⊕ C)) (y : M.Γ M.k₁) (m : List (M.Γ M.k₁)) (ta : List A)
    (t : List B) :
    TM2.step (firstProg M C e₀ e₁)
        (⟨some (Sum.inr FL.l4), (v, b), fstk (Function.update S M.k₁ (y :: m)) [] [] ta t o⟩ :
          FCfg M A B C) =
      some ⟨some (Sum.inr FL.l4), (v, some (Sum.inr (Sum.inl (e₁ y)))),
        fstk (Function.update S M.k₁ m) [] [] ta (e₁ y :: t) o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_TB, fstk_set_M, getB]

theorem f4_nil (b : Option (A ⊕ B ⊕ C)) (ta : List A) (t : List B) :
    TM2.step (firstProg M C e₀ e₁)
        (⟨some (Sum.inr FL.l4), (v, b), fstk (Function.update S M.k₁ []) [] [] ta t o⟩ :
          FCfg M A B C) =
      some ⟨some (Sum.inr FL.l5), (v, none),
        fstk (Function.update S M.k₁ []) [] [] ta t o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_M]

theorem loop4 (ta : List A) : ∀ (m : List (M.Γ M.k₁)) (t : List B) (b : Option (A ⊕ B ⊕ C)),
    (flip bind (TM2.step (firstProg M C e₀ e₁)))^[m.length + 1]
        (some (⟨some (Sum.inr FL.l4), (v, b), fstk (Function.update S M.k₁ m) [] [] ta t o⟩ :
          FCfg M A B C)) =
      some ⟨some (Sum.inr FL.l5), (v, none),
        fstk (Function.update S M.k₁ []) [] [] ta (m.reverse.map e₁ ++ t) o⟩ := by
  intro m
  induction m with
  | nil => intro t b; exact f4_nil e₀ e₁ v S o b ta t
  | cons y m ih =>
    intro t b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (firstProg M C e₀ e₁))
        (some (⟨some (Sum.inr FL.l4), (v, b),
          fstk (Function.update S M.k₁ (y :: m)) [] [] ta t o⟩ : FCfg M A B C)) =
        some ⟨some (Sum.inr FL.l4), (v, some (Sum.inr (Sum.inl (e₁ y)))),
          fstk (Function.update S M.k₁ m) [] [] ta (e₁ y :: t) o⟩ :=
      f4_cons e₀ e₁ v S o b y m ta t
    rw [e, ih]; simp

/-! ### `l5`: the first component goes to the output -/

theorem f5_cons (b : Option (A ⊕ B ⊕ C)) (a : B) (ta : List A) (t : List B) :
    TM2.step (firstProg M C e₀ e₁)
        (⟨some (Sum.inr FL.l5), (v, b), fstk S [] [] ta (a :: t) o⟩ : FCfg M A B C) =
      some ⟨some (Sum.inr FL.l5), (v, some (Sum.inr (Sum.inl a))),
        fstk S [] [] ta t (Sum.inl a :: o)⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_TB, fstk_set_O, getB]

theorem f5_nil (b : Option (A ⊕ B ⊕ C)) (ta : List A) :
    TM2.step (firstProg M C e₀ e₁)
        (⟨some (Sum.inr FL.l5), (v, b), fstk S [] [] ta [] o⟩ : FCfg M A B C) =
      some ⟨none, (v, none), fstk S [] [] ta [] o⟩ := by
  simp [TM2.step, firstProg, TM2.stepAux, fstk_set_TB]

theorem loop5 (ta : List A) : ∀ (t : List B) (o : List (B ⊕ C)) (b : Option (A ⊕ B ⊕ C)),
    (flip bind (TM2.step (firstProg M C e₀ e₁)))^[t.length + 1]
        (some (⟨some (Sum.inr FL.l5), (v, b), fstk S [] [] ta t o⟩ : FCfg M A B C)) =
      some ⟨none, (v, none), fstk S [] [] ta [] (t.reverse.map Sum.inl ++ o)⟩ := by
  intro t
  induction t with
  | nil => intro o b; exact f5_nil e₀ e₁ v S o b ta
  | cons a t ih =>
    intro o b
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (firstProg M C e₀ e₁))
        (some (⟨some (Sum.inr FL.l5), (v, b), fstk S [] [] ta (a :: t) o⟩ : FCfg M A B C)) =
        some ⟨some (Sum.inr FL.l5), (v, some (Sum.inr (Sum.inl a))),
          fstk S [] [] ta t (Sum.inl a :: o)⟩ :=
      f5_cons e₀ e₁ v S o b a ta t
    rw [e, ih]; simp

/-! ### The whole run -/

omit [Inhabited A] [Inhabited B] [Inhabited C] in
theorem fstk_nil :
    (fstk (fun _ => []) [] [] [] [] [] : ∀ k, List (FstΓ M A B C k)) = fun _ => [] := by
  funext j; rcases j with j | (_ | _ | _ | _ | _) <;> rfl

omit [Inhabited A] [Inhabited B] [Inhabited C] in
theorem fstk_nil_I (i : List (A ⊕ C)) :
    (fstk (fun _ => []) i [] [] [] [] : ∀ k, List (FstΓ M A B C k)) =
      Function.update (fun _ => [] : ∀ k, List (FstΓ M A B C k)) (Sum.inr FX.I) i :=
  (fstk_set_I (fun _ => []) [] [] [] [] [] i).symm.trans (by rw [fstk_nil])

omit [Inhabited A] [Inhabited B] [Inhabited C] in
theorem fstk_nil_O (o : List (B ⊕ C)) :
    (fstk (fun _ => []) [] [] [] [] o : ∀ k, List (FstΓ M A B C k)) =
      Function.update (fun _ => [] : ∀ k, List (FstΓ M A B C k)) (Sum.inr FX.O) o :=
  (fstk_set_O (fun _ => []) [] [] [] [] [] o).symm.trans (by rw [fstk_nil])

omit [Inhabited A] [Inhabited B] [Inhabited C] in
theorem embF_init (b : Option (A ⊕ B ⊕ C)) (i : List (A ⊕ C)) (w : List C) (ta : List A)
    (tb : List B) (o : List (B ⊕ C)) (l : List (M.Γ M.k₀)) :
    embF b i w ta tb o (initList M l) =
      (⟨some (Sum.inl M.main), (M.initialState, b),
        fstk (Function.update (fun _ => []) M.k₀ l) i w ta tb o⟩ : FCfg M A B C) := by
  rw [initList_eq]; rfl

omit [Inhabited A] [Inhabited B] [Inhabited C] in
theorem embF_halt (b : Option (A ⊕ B ⊕ C)) (i : List (A ⊕ C)) (w : List C) (ta : List A)
    (tb : List B) (o : List (B ⊕ C)) (m : List (M.Γ M.k₁)) :
    embF b i w ta tb o (haltList M m) =
      (⟨some (Sum.inr FL.l3), (M.initialState, b),
        fstk (Function.update (fun _ => []) M.k₁ m) i w ta tb o⟩ : FCfg M A B C) := by
  rw [haltList_eq]; rfl

theorem filterMap_const_none {γ δ : Type} (l : List γ) :
    l.filterMap (fun _ => (none : Option δ)) = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp

theorem gpair_left {A C : Type} (x : List A) (w : List C) :
    (gpair (x, w)).filterMap Sum.getLeft? = x := by
  have h1 : (Sum.getLeft? ∘ (Sum.inl : A → A ⊕ C) : A → Option A) = some := rfl
  have h2 : (Sum.getLeft? ∘ (Sum.inr : C → A ⊕ C) : C → Option A) = fun _ => none := rfl
  simp only [gpair, List.filterMap_append, List.filterMap_map, h1, h2,
    List.filterMap_some, filterMap_const_none, List.append_nil]

theorem gpair_right {A C : Type} (x : List A) (w : List C) :
    (gpair (x, w)).filterMap Sum.getRight? = w := by
  have h1 : (Sum.getRight? ∘ (Sum.inl : A → A ⊕ C) : A → Option C) = fun _ => none := rfl
  have h2 : (Sum.getRight? ∘ (Sum.inr : C → A ⊕ C) : C → Option C) = some := rfl
  simp only [gpair, List.filterMap_append, List.filterMap_map, h1, h2,
    List.filterMap_some, filterMap_const_none, List.nil_append]

theorem gpair_length {A C : Type} (x : List A) (w : List C) :
    (gpair (x, w)).length = x.length + w.length := by
  simp [gpair]

/-- The run of the composite on a pair. -/
theorem first_run [Fintype A] [Fintype B] [Fintype C] (x : List A) (w0 : List C)
    (m : List (M.Γ M.k₁)) (s : ℕ)
    (h : (flip bind (TM2.step M.m))^[s] (some (initList M (x.map e₀))) = some (haltList M m)) :
    ∃ n, n ≤ s + 2 * x.length + 2 * w0.length + 2 * m.length + 5 ∧
      (flip bind (TM2.step (firstProg M C e₀ e₁)))^[n]
          (some (initList (firstM M C e₀ e₁) (gpair (x, w0)))) =
        some (haltList (firstM M C e₀ e₁) (gpair (m.map e₁, w0))) := by
  have q1 : (flip bind (TM2.step (firstProg M C e₀ e₁)))^[(gpair (x, w0)).length + 1]
      (some (initList (firstM M C e₀ e₁) (gpair (x, w0)))) =
      some (⟨some (Sum.inr FL.l2), (M.initialState, none),
        fstk (fun _ => []) [] w0.reverse x.reverse [] []⟩ : FCfg M A B C) := by
    have := loop1 e₀ e₁ M.initialState (fun _ => []) [] [] (gpair (x, w0)) [] [] none
    rw [gpair_left, gpair_right, List.append_nil, List.append_nil, fstk_nil_I] at this
    exact (congrArg (fun c => (flip bind (TM2.step (firstProg M C e₀ e₁)))^[
      (gpair (x, w0)).length + 1] (some c))
      (initList_eq (firstM M C e₀ e₁) (gpair (x, w0)))).trans this
  have q2 : (flip bind (TM2.step (firstProg M C e₀ e₁)))^[x.reverse.length + 1]
      (some (⟨some (Sum.inr FL.l2), (M.initialState, none),
        fstk (fun _ => []) [] w0.reverse x.reverse [] []⟩ : FCfg M A B C)) =
      some (embF none [] w0.reverse [] [] [] (initList M (x.map e₀))) := by
    have := loop2 e₀ e₁ M.initialState w0.reverse ([] : List (B ⊕ C)) [] x.reverse
      (fun _ => []) none
    rw [embF_init]
    simpa using this
  have q3 := simulate (TM2.step M.m) (TM2.step (firstProg M C e₀ e₁))
    (embF none [] w0.reverse [] [] []) (stepF e₀ e₁ none [] w0.reverse [] [] []) s _ _ h
  rw [embF_halt] at q3
  have q4 : (flip bind (TM2.step (firstProg M C e₀ e₁)))^[w0.reverse.length + 1]
      (some (⟨some (Sum.inr FL.l3), (M.initialState, none),
        fstk (Function.update (fun _ => []) M.k₁ m) [] w0.reverse [] [] []⟩ : FCfg M A B C)) =
      some (⟨some (Sum.inr FL.l4), (M.initialState, none),
        fstk (Function.update (fun _ => []) M.k₁ m) [] [] [] [] (w0.map Sum.inr)⟩ :
          FCfg M A B C) := by
    have := loop3 e₀ e₁ M.initialState (Function.update (fun _ => []) M.k₁ m) ([] : List A)
      ([] : List B) w0.reverse [] none
    simpa using this
  have q5 : (flip bind (TM2.step (firstProg M C e₀ e₁)))^[m.length + 1]
      (some (⟨some (Sum.inr FL.l4), (M.initialState, none),
        fstk (Function.update (fun _ => []) M.k₁ m) [] [] [] [] (w0.map Sum.inr)⟩ :
          FCfg M A B C)) =
      some (⟨some (Sum.inr FL.l5), (M.initialState, none),
        fstk (fun _ => []) [] [] [] (m.reverse.map e₁) (w0.map Sum.inr)⟩ : FCfg M A B C) := by
    have := loop4 e₀ e₁ M.initialState (fun _ => []) (w0.map Sum.inr) ([] : List A) m [] none
    simpa using this
  have q6 : (flip bind (TM2.step (firstProg M C e₀ e₁)))^[(m.reverse.map e₁).length + 1]
      (some (⟨some (Sum.inr FL.l5), (M.initialState, none),
        fstk (fun _ => []) [] [] [] (m.reverse.map e₁) (w0.map Sum.inr)⟩ : FCfg M A B C)) =
      some (haltList (firstM M C e₀ e₁) (gpair (m.map e₁, w0))) := by
    have := loop5 e₀ e₁ M.initialState (fun _ => []) ([] : List A) (m.reverse.map e₁)
      (w0.map Sum.inr) none
    rw [fstk_nil_O] at this
    refine this.trans (Eq.trans ?_
      (congrArg some (haltList_eq (firstM M C e₀ e₁) (gpair (m.map e₁, w0)))).symm)
    simp [gpair]
    rfl
  refine ⟨_, ?_, iter_trans _ (iter_trans _ (iter_trans _ (iter_trans _ (iter_trans _ q1 q2) q3)
    q4) q5) q6⟩
  simp only [gpair_length, List.length_reverse, List.length_map]
  omega

/-- If `f` is polynomial-time computable for the encodings `ea`, `eb` then so is
`(a, w) ↦ (f a, w)` for the pair encodings. -/
theorem first_polyTime {α β A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [Inhabited A] [Inhabited B] [Inhabited C]
    (ea : α → List A) (eb : β → List B) (f : α → β)
    (c : Turing.TM2ComputableInPolyTime ea eb f) :
    Nonempty (Turing.TM2ComputableInPolyTime
      (fun p : α × List C => gpair (ea p.1, p.2))
      (fun p : β × List C => gpair (eb p.1, p.2))
      (fun p : α × List C => (f p.1, p.2))) := by
  let e₀ : A → c.tm.Γ c.tm.k₀ := fun a => c.inputAlphabet.invFun a
  let e₁ : c.tm.Γ c.tm.k₁ → B := fun y => c.outputAlphabet y
  let T : Polynomial ℕ :=
    c.time + Polynomial.C 2 * (Polynomial.X + Polynomial.C (maxPush c.tm) * c.time) +
      Polynomial.C 2 * Polynomial.X + Polynomial.C 5
  have key : ∀ p : α × List C, ∃ n, n ≤ T.eval (gpair (ea p.1, p.2)).length ∧
      (flip bind (TM2.step (firstProg c.tm C e₀ e₁)))^[n]
          (some (initList (firstM c.tm C e₀ e₁) (gpair (ea p.1, p.2)))) =
        some (haltList (firstM c.tm C e₀ e₁) (gpair (eb (f p.1), p.2))) := by
    rintro ⟨a, w⟩
    have hs : ∃ s, s ≤ Polynomial.eval (ea a).length c.time ∧
        (flip bind (TM2.step c.tm.m))^[s] (some (initList c.tm ((ea a).map e₀))) =
          some (haltList c.tm (List.map c.outputAlphabet.invFun (eb (f a)))) :=
      ⟨(c.outputsFun a).steps, (c.outputsFun a).steps_le_m, (c.outputsFun a).evals_in_steps⟩
    obtain ⟨s, b1, h⟩ := hs
    obtain ⟨n, hn, hrun⟩ := first_run (C := C) e₀ e₁ (ea a) w _ s h
    have hm : (List.map c.outputAlphabet.invFun (eb (f a))).map e₁ = eb (f a) := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id (eb (f a))]
      exact List.map_congr_left fun y _ => c.outputAlphabet.right_inv y
    rw [hm] at hrun
    refine ⟨n, hn.trans ?_, hrun⟩
    have h' := h
    rw [haltList_eq, initList_eq] at h'
    have hlen := run_length c.tm c.tm.k₁ s _ _ h'
    simp only [Function.update_self, List.length_map] at hlen
    have hin : ((Function.update (fun _ => [] : ∀ k, List (c.tm.Γ k)) c.tm.k₀ ((ea a).map e₀))
        c.tm.k₁).length ≤ (ea a).length := by
      by_cases hk : c.tm.k₁ = c.tm.k₀
      · rw [hk, Function.update_self, List.length_map]
      · rw [Function.update_of_ne hk]; simp
    have b2 : Polynomial.eval (ea a).length c.time ≤
        Polynomial.eval ((ea a).length + w.length) c.time :=
      eval_mono _ (by omega)
    have hmul : maxPush c.tm * s ≤
        maxPush c.tm * Polynomial.eval ((ea a).length + w.length) c.time :=
      Nat.mul_le_mul_left _ (b1.trans b2)
    simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, gpair_length, List.length_map]
    omega
  exact ⟨{
    tm := firstM c.tm C e₀ e₁
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := T
    outputsFun := fun p =>
      { steps := Classical.choose (key p)
        evals_in_steps := by
          have hm : ∀ (γ : Type) (l : List γ), List.map (Equiv.refl γ).invFun l = l :=
            fun γ l => by simp
          exact (congrArg (fun l => (flip bind (TM2.step (firstProg c.tm C e₀ e₁)))^[
            Classical.choose (key p)] (some (initList (firstM c.tm C e₀ e₁) l)))
            (hm _ (gpair (ea p.1, p.2)))).trans ((Classical.choose_spec (key p)).2.trans
            (congrArg (fun l => some (haltList (firstM c.tm C e₀ e₁) l))
              (hm _ (gpair (eb (f p.1), p.2))).symm))
        steps_le_m := (Classical.choose_spec (key p)).1 } }⟩

end PEqualNP.Library.Machines.Gen
end


-- ==== PEqualNP.TMC.Fan
section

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
end


-- ==== PEqualNP.TMC.Table
section

/-! # Finite tables: any function of a fixed-length prefix is polynomial-time

`tree K f` is a decision-tree block of depth `K`: it pops `K` bits (missing bits read as `false`)
and pushes `f` of them. Hence for any `f : List Bool → List Bool` and `K`,
`x ↦ f (padTo (replicate K false) x)` is polynomial-time (`table_polyTime`), and likewise any
`f : List Bool → Bool` with `encodeBool` output (`tableB_polyTime`).
Uses: finite transition tables, decoding fixed-width fields, Boolean logic on fixed-width inputs.
-/

namespace TMC.Table
open TMC Prog TMC.Add TMC.ZipNat TMC.Conv TMC.Pad PEqualNP.CircuitLowerBounds

def tree : ℕ → (List Bool → List Bool) → BB 6
  | 0, f => TMC.B.clr (pushL 1 (f []).reverse .done)
  | K + 1, f => TMC.B.popA 0 (.branch (accSat id) (tree K (fun l => f (true :: l))) (tree K (fun l => f (false :: l))))

theorem tree_run : ∀ (K : ℕ) (f : List Bool → List Bool) (v : Option Bool) (S : BS 6),
    Blk.run (tree K f) (v, S) =
      (none, Function.update (Function.update S 0 ((S 0).drop K)) 1
        (f (padTo (List.replicate K false) (S 0)) ++ S 1))
  | 0, f, v, S => by
      simp only [tree, TMC.B.clr, Blk.run, run_pushL, List.reverse_reverse, List.drop_zero]
      congr 1
      simp [padTo]
  | K + 1, f, v, S => by
      simp only [tree, TMC.B.popA, Blk.run]
      rw [List.replicate_succ, padTo_cons]
      cases h : S 0 with
      | nil =>
        simp only [List.head?_nil, accSat, cond_false, Option.getD_none, List.tail_nil]
        rw [tree_run K]
        congr 1
        funext k; simp only [Function.update_apply]; split_ifs <;> simp_all [padTo]
      | cons b t =>
        simp only [List.head?_cons, Option.getD_some, List.tail_cons]
        cases b
        · simp only [accSat, id, cond_false]
          rw [tree_run K]
          congr 1
          funext k; simp only [Function.update_apply]; split_ifs <;> simp_all
        · simp only [accSat, id, cond_true]
          rw [tree_run K]
          congr 1
          funext k; simp only [Function.update_apply]; split_ifs <;> simp_all

def tableP (K : ℕ) (f : List Bool → List Bool) : BP 6 := .seq (.blk (tree K f)) (moveTo 0 [])

/-- **Finite table**: `x ↦ f (first K bits of x, padded with false)` is polynomial-time. -/
theorem table_polyTime (K : ℕ) (f : List Bool → List Bool) :
    PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x) (fun y : List Bool => y)
      (fun x => f (padTo (List.replicate K false) x)) := by
  refine computableInPolyTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ (tableP K f) 0 1 none
    (Equiv.refl _) (Equiv.refl _) (Polynomial.C 2 * Polynomial.X + Polynomial.C 4) (fun x => ?_)
  simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1]
  have h1 := Run.blk (tree K f) (none, mk x [] [] [] [] [])
  rw [tree_run] at h1
  have h2 := moveTo_run (0 : Fin 6) [] (by simp) (by simp) none
    (Function.update (Function.update (mk x [] [] [] [] []) 0 ((mk x [] [] [] [] [] 0).drop K)) 1
      (f (padTo (List.replicate K false) (mk x [] [] [] [] [] 0)) ++ mk x [] [] [] [] [] 1))
  have e2 : moveToS (0 : Fin 6) []
      (Function.update (Function.update (mk x [] [] [] [] []) 0 ((mk x [] [] [] [] [] 0).drop K)) 1
        (f (padTo (List.replicate K false) (mk x [] [] [] [] [] 0)) ++ mk x [] [] [] [] [] 1)) =
      mk [] (f (padTo (List.replicate K false) x)) [] [] [] [] := by
    funext k; fin_cases k <;> simp [moveToS, mk, Function.update_apply]
  rw [e2] at h2
  refine ⟨_, ?_, Run.seq h1 h2⟩
  simp [Function.update_apply, mk]
  omega

/-- **Finite Boolean table** with `encodeBool` output. -/
theorem tableB_polyTime (K : ℕ) (f : List Bool → Bool) :
    PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x) Computability.encodeBool
      (fun x => f (padTo (List.replicate K false) x)) :=
  TMC.Pipeline.retype _ _ _ id (fun _ => rfl) (fun _ => rfl) (table_polyTime K (fun l => [f l]))

end TMC.Table

#print axioms TMC.Table.table_polyTime
#print axioms TMC.Table.tableB_polyTime
end


-- ==== PEqualNP.TMC.Index
section

/-! # From `(x, i)` to the head-function input format

`eu_polyTime j : (x, i) ↦ (j, |x|, ν i)` in format `EU` (unary, unary, `Nat.bits`), on `encodePair`.
`headOf hP j`: composing with a head-position machine `P` gives `(x, i) ↦ Nat.bits (P (j, |x|, ν i))`.
-/

namespace TMC.Index
open TMC Prog TMC.Add TMC.ZipNat TMC.Conv TMC.Pad TMC.Bridge PEqualNP.CircuitLowerBounds

theorem nu_eq_val : ∀ l : List Bool, nu l = TMC.Cmp.val l
  | [] => rfl
  | x :: t => by
      have := nu_eq_val t
      simp only [nu, List.foldr_cons] at this ⊢
      rw [this, TMC.Cmp.val]; cases x <;> simp <;> ring

theorem bits_nu (l : List Bool) : Nat.bits (nu l) = ZipN.norm l := by
  rw [nu_eq_val, ZipN.bits_val_norm]

variable {n : ℕ}

/-! ### pairs → unary length -/

def lenB (a b : Fin n) : BB n := TMC.B.popA a (TMC.B.popA a (TMC.B.pushC b true (TMC.B.peekA a .done)))

theorem lenL_run (a b : Fin n) (hab : a ≠ b) (R : List Bool) : ∀ (D : List Bool) (S : BS n),
    S a = pairs D ++ false :: R →
    ∃ t, t ≤ 2 * D.length + 1 ∧
      Run (.whil (accSat id) (.blk (lenB a b)) : BP n) ((S a).head?, S)
        (some false, Function.update (Function.update S a (false :: R)) b (List.replicate D.length true ++ S b)) t
  | [], S, h => ⟨1, le_refl _, by
      have h' : S a = false :: R := by simpa [pairs] using h
      refine Run.reto (Run.whil_f (by simp [h', accSat])) ?_
      rw [h']
      simp only [List.head?_cons, List.length_nil, List.replicate_zero, List.nil_append]
      rw [upd_self_of S a _ h', Function.update_eq_self]⟩
  | x :: D, S, h => by
      have h' : S a = true :: x :: (pairs D ++ false :: R) := by simpa [pairs] using h
      let S' := Function.update (Function.update S a (pairs D ++ false :: R)) b (true :: S b)
      obtain ⟨t', ht', hr⟩ := lenL_run a b hab R D S' (by simp [S', Function.update_apply, hab])
      refine ⟨1 + t' + 1, by simp; omega, ?_⟩
      have hb : Blk.run (lenB a b) ((S a).head?, S) = ((S' a).head?, S') := by
        simp only [lenB, TMC.B.popA, TMC.B.pushC, TMC.B.peekA, Blk.run, h']
        congr 1
        · simp [S', Function.update_apply, hab]
        · funext k; simp only [S', Function.update_apply]; split_ifs <;> simp_all
      have e : Function.update (Function.update S' a (false :: R)) b (List.replicate D.length true ++ S' b) =
          Function.update (Function.update S a (false :: R)) b (List.replicate (x :: D).length true ++ S b) := by
        funext k; simp only [S', Function.update_apply]; split_ifs <;> simp_all [List.replicate_succ']
      rw [← e]
      exact Run.whil_t (by simp [h', accSat]) (hb ▸ Run.blk _ _) hr

/-! ### the machine -/

def euP (j : ℕ) : BP 6 :=
  .seq (.blk (TMC.B.peekA 0 .done)) (.seq (.whil (accSat id) (.blk (lenB 0 2)))
  (.seq (.blk (TMC.B.popA 0 .done)) (.seq (moveTo 0 [3]) (.seq (moveWhile 3 (fun b => !b) [])
  (.seq (moveTo 3 [1]) (.seq (.blk (TMC.B.pushC 1 false .done)) (.seq (moveTo 2 [1])
  (.blk (TMC.B.pushC 1 false (pushL 1 (List.replicate j true) .done))))))))))

theorem euP_run (j : ℕ) (X I : List Bool) : ∃ t, t ≤ 4 * X.length + 6 * I.length + 16 ∧
    Run (euP j) (none, mk (pairs X ++ false :: I) [] [] [] [] [])
      (none, mk [] (List.replicate j true ++ false :: (List.replicate X.length true ++ false :: ZipN.norm I))
        [] [] [] []) t := by
  have h1 := Run.blk (TMC.B.peekA 0 .done : BB 6) (none, mk (pairs X ++ false :: I) [] [] [] [] [])
  have e1 : Blk.run (TMC.B.peekA 0 .done : BB 6) (none, mk (pairs X ++ false :: I) [] [] [] [] []) =
      ((mk (pairs X ++ false :: I) [] [] [] [] [] 0).head?, mk (pairs X ++ false :: I) [] [] [] [] []) := by
    simp [TMC.B.peekA, Blk.run]
  rw [e1] at h1
  obtain ⟨t2, ht2, h2⟩ := lenL_run (0 : Fin 6) 2 (by decide) I X (mk (pairs X ++ false :: I) [] [] [] [] []) (by simp [mk])
  have e2 : Function.update (Function.update (mk (pairs X ++ false :: I) [] [] [] [] []) 0 (false :: I)) 2
      (List.replicate X.length true ++ mk (pairs X ++ false :: I) [] [] [] [] [] 2) =
      mk (false :: I) [] (List.replicate X.length true) [] [] [] := by
    funext k; fin_cases k <;> simp [mk, Function.update_apply]
  rw [e2] at h2
  have h3 := Run.blk (TMC.B.popA 0 .done : BB 6) (some false, mk (false :: I) [] (List.replicate X.length true) [] [] [])
  have e3 : Blk.run (TMC.B.popA 0 .done : BB 6) (some false, mk (false :: I) [] (List.replicate X.length true) [] [] []) =
      (some false, mk I [] (List.replicate X.length true) [] [] []) := by
    simp only [TMC.B.popA, Blk.run]
    refine Prod.ext (by simp [mk]) ?_
    funext k; fin_cases k <;> simp [mk, Function.update_apply]
  rw [e3] at h3
  have h4 := moveTo_run (0 : Fin 6) [3] (by simp) (by simp) (some false) (mk I [] (List.replicate X.length true) [] [] [])
  have e4 : moveToS (0 : Fin 6) [3] (mk I [] (List.replicate X.length true) [] [] []) =
      mk [] [] (List.replicate X.length true) I.reverse [] [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e4] at h4
  have h5 := moveWhile_run (3 : Fin 6) (fun b => !b) [] (by simp) (by simp) none
    (mk [] [] (List.replicate X.length true) I.reverse [] [])
  have e5 : moveWhileS (3 : Fin 6) (fun b => !b) [] (mk [] [] (List.replicate X.length true) I.reverse [] []) =
      mk [] [] (List.replicate X.length true) (I.reverse.dropWhile (fun b => !b)) [] [] := by
    funext k; fin_cases k <;> simp [moveWhileS, mk]
  rw [e5] at h5
  have h6 := moveTo_run (3 : Fin 6) [1] (by simp) (by simp)
    (((mk [] [] (List.replicate X.length true) I.reverse [] [] 3).dropWhile (fun b => !b)).head?)
    (mk [] [] (List.replicate X.length true) (I.reverse.dropWhile (fun b => !b)) [] [])
  have e6 : moveToS (3 : Fin 6) [1] (mk [] [] (List.replicate X.length true) (I.reverse.dropWhile (fun b => !b)) [] []) =
      mk [] (ZipN.norm I) (List.replicate X.length true) [] [] [] := by
    funext k; fin_cases k <;> simp [moveToS, mk, ZipN.norm]
  rw [e6] at h6
  have h7 := Run.blk (TMC.B.pushC 1 false .done : BB 6) (none, mk [] (ZipN.norm I) (List.replicate X.length true) [] [] [])
  have e7 : Blk.run (TMC.B.pushC 1 false .done : BB 6) (none, mk [] (ZipN.norm I) (List.replicate X.length true) [] [] []) =
      (none, mk [] (false :: ZipN.norm I) (List.replicate X.length true) [] [] []) := by
    simp only [TMC.B.pushC, Blk.run]; congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e7] at h7
  have h8 := moveTo_run (2 : Fin 6) [1] (by simp) (by simp) none (mk [] (false :: ZipN.norm I) (List.replicate X.length true) [] [] [])
  have e8 : moveToS (2 : Fin 6) [1] (mk [] (false :: ZipN.norm I) (List.replicate X.length true) [] [] []) =
      mk [] (List.replicate X.length true ++ false :: ZipN.norm I) [] [] [] [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e8] at h8
  have h9 := Run.blk (TMC.B.pushC 1 false (pushL 1 (List.replicate j true) .done) : BB 6)
    (none, mk [] (List.replicate X.length true ++ false :: ZipN.norm I) [] [] [] [])
  have e9 : Blk.run (TMC.B.pushC 1 false (pushL 1 (List.replicate j true) .done) : BB 6)
      (none, mk [] (List.replicate X.length true ++ false :: ZipN.norm I) [] [] [] []) =
      (none, mk [] (List.replicate j true ++ false :: (List.replicate X.length true ++ false :: ZipN.norm I)) [] [] [] []) := by
    simp only [TMC.B.pushC, Blk.run, run_pushL]
    congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e9] at h9
  refine ⟨_, ?_, Run.seq h1 (Run.seq h2 (Run.seq h3 (Run.seq h4 (Run.seq h5 (Run.seq h6 (Run.seq h7 (Run.seq h8 h9)))))))⟩
  have l1 : (I.reverse.takeWhile (fun b => !b)).length ≤ I.length := by
    simpa using (List.takeWhile_prefix (fun b => !b) (l := I.reverse)).length_le
  have l2 : (I.reverse.dropWhile (fun b => !b)).length ≤ I.length := by
    simpa using (List.dropWhile_suffix (fun b => !b) (l := I.reverse)).length_le
  simp [mk] at ht2 l1 l2 ⊢
  omega

theorem euB_polyTime (j : ℕ) : PEqualNP.Library.ComputableInPolyTime
    (fun p : List Bool × List Bool => pairs p.1 ++ false :: p.2) EU (fun p => (j, p.1.length, nu p.2)) := by
  refine computableInPolyTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ (euP j) 0 1 none
    (Equiv.refl _) (Equiv.refl _) (Polynomial.C 6 * Polynomial.X + Polynomial.C 17) (fun p => ?_)
  obtain ⟨t, ht, hr⟩ := euP_run j p.1 p.2
  simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1]
  refine ⟨t, ?_, by simpa [EU, bits_nu] using hr⟩
  have : (pairs p.1).length = 2 * p.1.length := length_pairs _
  simp; omega

/-- **Head input from an index**: `(x, i) ↦ (j, |x|, ν i)` on `encodePair`, in the format `EU`. -/
theorem eu_polyTime (j : ℕ) : PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair EU
    (fun p : List Bool × List Bool => (j, p.1.length, nu p.2)) := by
  have h := TMC.Pipeline.comp
    (TMC.Pipeline.retype PEqualNP.Library.encodePair (fun p : List Bool × List Bool => pairs p.1 ++ false :: p.2)
      (fun p => p) id (fun _ => rfl) (fun _ => rfl) pairIn_polyTime) (euB_polyTime j)
  exact h

/-- **Head positions of an index**: with a machine for `P`, `(x, i) ↦ Nat.bits (P (j, |x|, ν i))`. -/
theorem headOf {P : ℕ × ℕ × ℕ → ℕ} (hP : PEqualNP.Library.ComputableInPolyTime EU Nat.bits P) (j : ℕ) :
    PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair Nat.bits
      (fun p : List Bool × List Bool => P (j, p.1.length, nu p.2)) :=
  TMC.Pipeline.comp (eu_polyTime j) hP

end TMC.Index

#print axioms TMC.Index.headOf
end


-- ==== PEqualNP.TMC.Atoms
section

/-! # Building calculator stacks from an index `(x, i)`

* `fanC`: fan-out with concatenated outputs, `a ↦ eb (f a) ++ ec (g a)`; with `encodeNat` outputs this
  builds calculator stacks of any depth from separate machines.
* `pow2X_polyTime : (x, i) ↦ encodeNat (2 ^ |x|)` on `encodePair`.
-/

namespace TMC.Atoms
open TMC Prog TMC.Add TMC.ZipNat TMC.Conv TMC.Pad TMC.Bridge PEqualNP.CircuitLowerBounds
open PEqualNP.Library PEqualNP.Library.Machines

/-- **Fan-out, concatenated**: `a ↦ eb (f a) ++ ec (g a)`. -/
theorem fanC {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : α → γ} (hf : ComputableInPolyTime ea eb f) (hg : ComputableInPolyTime ea ec g) :
    ComputableInPolyTime ea (fun q : β × γ => eb q.1 ++ ec q.2) (fun a => (f a, g a)) :=
  TMC.Pipeline.comp (TMC.Fan.fan hf hg)
    (TMC.Pipeline.retype (fun q : β × γ => encodePair (eb q.1, ec q.2)) (fun q : β × γ => eb q.1 ++ ec q.2)
      (fun q => q) (fun q => (eb q.1, ec q.2)) (fun _ => rfl) (fun _ => rfl) cpt_append)

theorem bits_two_pow (n : ℕ) : Nat.bits (2 ^ n) = List.replicate n false ++ [true] := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 2 ^ (n + 1) = Nat.bit false (2 ^ n) := by simp [Nat.bit, pow_succ]; ring
    rw [h, Nat.bits_append_bit _ _ (by intro h0; exact absurd h0 (by positivity)), ih]
    simp [List.replicate_succ]

variable {n : ℕ}

def p2B (a b : Fin n) : BB n :=
  TMC.B.popA a (TMC.B.popA a (TMC.B.pushC b false (TMC.B.pushC b true (TMC.B.peekA a .done))))

theorem p2L_run (a b : Fin n) (hab : a ≠ b) (R : List Bool) : ∀ (D : List Bool) (S : BS n),
    S a = pairs D ++ false :: R →
    ∃ t, t ≤ 2 * D.length + 1 ∧
      Run (.whil (accSat id) (.blk (p2B a b)) : BP n) ((S a).head?, S)
        (some false, Function.update (Function.update S a (false :: R)) b
          (pairs (List.replicate D.length false) ++ S b)) t
  | [], S, h => ⟨1, le_refl _, by
      have h' : S a = false :: R := by simpa [pairs] using h
      refine Run.reto (Run.whil_f (by simp [h', accSat])) ?_
      rw [h']
      simp only [List.head?_cons, List.length_nil, List.replicate_zero, pairs, List.flatMap_nil, List.nil_append]
      rw [upd_self_of S a _ h', Function.update_eq_self]⟩
  | x :: D, S, h => by
      have h' : S a = true :: x :: (pairs D ++ false :: R) := by simpa [pairs] using h
      let S' := Function.update (Function.update S a (pairs D ++ false :: R)) b (true :: false :: S b)
      obtain ⟨t', ht', hr⟩ := p2L_run a b hab R D S' (by simp [S', Function.update_apply, hab])
      refine ⟨1 + t' + 1, by simp; omega, ?_⟩
      have hb : Blk.run (p2B a b) ((S a).head?, S) = ((S' a).head?, S') := by
        simp only [p2B, TMC.B.popA, TMC.B.pushC, TMC.B.peekA, Blk.run, h']
        congr 1
        · simp [S', Function.update_apply, hab]
        · funext k; simp only [S', Function.update_apply]; split_ifs <;> simp_all
      have e : Function.update (Function.update S' a (false :: R)) b
            (pairs (List.replicate D.length false) ++ S' b) =
          Function.update (Function.update S a (false :: R)) b
            (pairs (List.replicate (x :: D).length false) ++ S b) := by
        funext k; simp only [S', Function.update_apply]
        split_ifs <;> simp_all [List.replicate_succ', pairs]
      rw [← e]
      exact Run.whil_t (by simp [h', accSat]) (hb ▸ Run.blk _ _) hr

def pow2P : BP 6 :=
  .seq (.blk (TMC.B.pushC 1 false (TMC.B.pushC 1 true (TMC.B.pushC 1 true (TMC.B.peekA 0 .done)))))
  (.seq (.whil (accSat id) (.blk (p2B 0 1))) (.seq (.blk (TMC.B.popA 0 .done)) (moveTo 0 [])))

theorem pow2P_run (X I : List Bool) : ∃ t, t ≤ 2 * X.length + 2 * I.length + 6 ∧
    Run pow2P (none, mk (pairs X ++ false :: I) [] [] [] [] [])
      (none, mk [] (encodeNat (2 ^ X.length)) [] [] [] []) t := by
  have h1 := Run.blk (TMC.B.pushC 1 false (TMC.B.pushC 1 true (TMC.B.pushC 1 true (TMC.B.peekA 0 .done))) : BB 6)
    (none, mk (pairs X ++ false :: I) [] [] [] [] [])
  have e1 : Blk.run (TMC.B.pushC 1 false (TMC.B.pushC 1 true (TMC.B.pushC 1 true (TMC.B.peekA 0 .done))) : BB 6)
      (none, mk (pairs X ++ false :: I) [] [] [] [] []) =
      ((mk (pairs X ++ false :: I) [true, true, false] [] [] [] [] 0).head?,
        mk (pairs X ++ false :: I) [true, true, false] [] [] [] []) := by
    simp only [TMC.B.pushC, TMC.B.peekA, Blk.run]
    refine Prod.ext (by simp [mk, Function.update_apply]) ?_
    funext k; fin_cases k <;> simp [mk, Function.update_apply]
  rw [e1] at h1
  obtain ⟨t2, ht2, h2⟩ := p2L_run (0 : Fin 6) 1 (by decide) I X
    (mk (pairs X ++ false :: I) [true, true, false] [] [] [] []) (by simp [mk])
  have e2 : Function.update (Function.update (mk (pairs X ++ false :: I) [true, true, false] [] [] [] []) 0
      (false :: I)) 1 (pairs (List.replicate X.length false) ++ mk (pairs X ++ false :: I) [true, true, false] [] [] [] [] 1) =
      mk (false :: I) (encodeNat (2 ^ X.length)) [] [] [] [] := by
    funext k; fin_cases k <;> simp [mk, Function.update_apply, encodeNat, bits_two_pow, pairs]
  rw [e2] at h2
  have h3 := Run.blk (TMC.B.popA 0 .done : BB 6) (some false, mk (false :: I) (encodeNat (2 ^ X.length)) [] [] [] [])
  have e3 : Blk.run (TMC.B.popA 0 .done : BB 6) (some false, mk (false :: I) (encodeNat (2 ^ X.length)) [] [] [] []) =
      (some false, mk I (encodeNat (2 ^ X.length)) [] [] [] []) := by
    simp only [TMC.B.popA, Blk.run]
    refine Prod.ext (by simp [mk]) ?_
    funext k; fin_cases k <;> simp [mk, Function.update_apply]
  rw [e3] at h3
  have h4 := moveTo_run (0 : Fin 6) [] (by simp) (by simp) (some false) (mk I (encodeNat (2 ^ X.length)) [] [] [] [])
  have e4 : moveToS (0 : Fin 6) [] (mk I (encodeNat (2 ^ X.length)) [] [] [] []) =
      mk [] (encodeNat (2 ^ X.length)) [] [] [] [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e4] at h4
  refine ⟨_, ?_, Run.seq h1 (Run.seq h2 (Run.seq h3 h4))⟩
  simp [mk]; omega

theorem pow2B_polyTime : ComputableInPolyTime
    (fun p : List Bool × List Bool => pairs p.1 ++ false :: p.2) encodeNat (fun p => 2 ^ p.1.length) := by
  refine computableInPolyTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ pow2P 0 1 none
    (Equiv.refl _) (Equiv.refl _) (Polynomial.C 2 * Polynomial.X + Polynomial.C 7) (fun p => ?_)
  obtain ⟨t, ht, hr⟩ := pow2P_run p.1 p.2
  simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1]
  refine ⟨t, ?_, hr⟩
  have : (pairs p.1).length = 2 * p.1.length := length_pairs _
  simp; omega

/-- **`2 ^ |x|`** on `encodePair (x, i)`. -/
theorem pow2X_polyTime : ComputableInPolyTime encodePair encodeNat
    (fun p : List Bool × List Bool => 2 ^ p.1.length) := by
  have h := TMC.Pipeline.comp
    (TMC.Pipeline.retype encodePair (fun p : List Bool × List Bool => pairs p.1 ++ false :: p.2)
      (fun p => p) id (fun _ => rfl) (fun _ => rfl) pairIn_polyTime) pow2B_polyTime
  exact h

/-- The Bool form of an index pair (`fan` needs Bool encodings). -/
abbrev EB : List Bool × List Bool → List Bool := fun p => pairs p.1 ++ false :: p.2

theorem toEB : ComputableInPolyTime encodePair EB (fun p => p) :=
  TMC.Pipeline.retype encodePair EB (fun p => p) id (fun _ => rfl) (fun _ => rfl) pairIn_polyTime

theorem sndB : ComputableInPolyTime EB (fun r : List Bool => r) (fun p => p.2) := by
  refine computableInPolyTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ TMC.Stack.dropP 0 1 none
    (Equiv.refl _) (Equiv.refl _) (Polynomial.C 10 * Polynomial.X + Polynomial.C 20) (fun p => ?_)
  have h1 := movePairs_run (0 : Fin 6) [] (by simp) (by simp) p.1 p.2 none
    (mk (pairs p.1 ++ false :: p.2) [] [] [] [] []) (by simp [mk])
  have e1 : (fun k => if k = (0 : Fin 6) then p.2 else if k ∈ ([] : List (Fin 6)) then
      pairs p.1.reverse ++ mk (pairs p.1 ++ false :: p.2) [] [] [] [] [] k
      else mk (pairs p.1 ++ false :: p.2) [] [] [] [] [] k) = mk p.2 [] [] [] [] [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e1] at h1
  have h2 := moveTo_run (0 : Fin 6) [2] (by simp) (by simp) none (mk p.2 [] [] [] [] [])
  have e2 : moveToS (0 : Fin 6) [2] (mk p.2 [] [] [] [] []) = mk [] [] p.2.reverse [] [] [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e2] at h2
  have h3 := moveTo_run (2 : Fin 6) [1] (by simp) (by simp) none (mk [] [] p.2.reverse [] [] [])
  have e3 : moveToS (2 : Fin 6) [1] (mk [] [] p.2.reverse [] [] []) = mk [] p.2 [] [] [] [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e3] at h3
  simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1]
  refine ⟨_, ?_, Run.seq h1 (Run.seq h2 h3)⟩
  have : (pairs p.1).length = 2 * p.1.length := length_pairs _
  simp [mk]
  omega

/-- A head position as a number: `(x, i) ↦ encodeNat (P (j, |x|, ν i))`, on the Bool form. -/
theorem headN {P : ℕ × ℕ × ℕ → ℕ} (hP : ComputableInPolyTime TMC.Bridge.EU Nat.bits P) (j : ℕ) :
    ComputableInPolyTime EB encodeNat (fun p : List Bool × List Bool => P (j, p.1.length, nu p.2)) := by
  have h := TMC.Pipeline.comp (TMC.Pipeline.comp (TMC.Index.euB_polyTime j) hP) bitsIn_polyTime
  exact h

/-- **Final step of every `idx`**: from an address machine on the Bool form, the `encodePair`
machine `(x, i) ↦ padTo i (Nat.bits (addr (x, i)))`. -/
theorem idxOf {addr : List Bool × List Bool → ℕ} (h : ComputableInPolyTime EB encodeNat addr) :
    ComputableInPolyTime encodePair (fun y : List Bool => y)
      (fun p : List Bool × List Bool => padTo p.2 (Nat.bits (addr p))) := by
  have hb := TMC.Pipeline.comp h bitsOut_polyTime
  have hp := TMC.Fan.fan hb sndB
  have hpad := TMC.Pipeline.retype (fun q : ℕ × List Bool => encodePair (Nat.bits q.1, q.2)) (fun y : List Bool => y)
    (fun q : ℕ × List Bool => padTo q.2 (Nat.bits q.1)) (fun q => (Nat.bits q.1, q.2)) (fun _ => rfl) (fun _ => rfl)
    TMC.Pad.pad_polyTime
  have h2 := TMC.Pipeline.comp toEB (TMC.Pipeline.comp hp hpad)
  exact h2

/-- **Example `idx`**: `(x, i) ↦ padTo i (Nat.bits (2 ^ |x| + P (0, |x|, ν i)))`, the witness-region
address of the succinct-tableau plan, for any head-position machine `P`. -/
theorem idxDemo {P : ℕ × ℕ × ℕ → ℕ} (hP : ComputableInPolyTime TMC.Bridge.EU Nat.bits P) :
    ComputableInPolyTime encodePair (fun y : List Bool => y)
      (fun p : List Bool × List Bool => padTo p.2 (Nat.bits (2 ^ p.1.length + P (0, p.1.length, nu p.2)))) := by
  refine idxOf ?_
  have hs := fanC pow2B_polyTime (headN hP 0)
  have ha := TMC.Pipeline.retype (fun q : ℕ × ℕ => encodeNat q.1 ++ encodeNat q.2) encodeNat
    (fun q : ℕ × ℕ => q.1 + q.2) (fun q => (q.1, q.2, [])) (fun _ => by simp) (fun _ => by simp)
    TMC.Calc.addR_polyTime
  have h := TMC.Pipeline.comp hs ha
  exact h

end TMC.Atoms

#print axioms TMC.Atoms.fanC
#print axioms TMC.Atoms.pow2X_polyTime
#print axioms TMC.Atoms.idxDemo
end


-- ==== PEqualNP.TMC.Split
section

/-! # Splitting the second component: `(x, y) ↦ (x, y.drop a)`

`chk` in the tableau rows receives `(x, reads ++ i)` with a fixed number `a` of read bits;
`dropB a` recovers `(x, i)` on the Bool form, and `takeB a` the reads.
-/

namespace TMC.Split
open TMC Prog TMC.Add TMC.ZipNat TMC.Conv TMC.Pad TMC.Bridge TMC.Atoms PEqualNP.CircuitLowerBounds
open PEqualNP.Library

/-- Pop `a` symbols from stack 0, then clear the accumulator. -/
def pops : ℕ → BB 6
  | 0 => TMC.B.clr .done
  | a + 1 => TMC.B.popA 0 (pops a)

theorem pops_run : ∀ (a : ℕ) (v : Option Bool) (S : BS 6),
    Blk.run (pops a) (v, S) = (none, Function.update S 0 ((S 0).drop a))
  | 0, v, S => by simp [pops, TMC.B.clr, Blk.run]
  | a + 1, v, S => by
      simp only [pops, TMC.B.popA, Blk.run]
      rw [pops_run a]
      congr 1
      funext k; simp only [Function.update_apply]; split_ifs <;> simp_all [List.drop_tail, Nat.add_comm]

def dropP (a : ℕ) : BP 6 :=
  .seq (.blk (TMC.B.pushC 2 false .done)) (.seq (movePairs 0 [2]) (.seq (.blk (pops a))
  (.seq (moveTo 0 [3]) (.seq (moveTo 3 [1]) (.seq (.blk (TMC.B.pushC 1 false .done)) (movePairs 2 [1]))))))

theorem dropP_run (a : ℕ) (X Y : List Bool) : ∃ t, t ≤ 4 * X.length + 4 * Y.length + 16 ∧
    Run (dropP a) (none, mk (pairs X ++ false :: Y) [] [] [] [] [])
      (none, mk [] (pairs X ++ false :: Y.drop a) [] [] [] []) t := by
  have h1 := Run.blk (TMC.B.pushC 2 false .done : BB 6) (none, mk (pairs X ++ false :: Y) [] [] [] [] [])
  have e1 : Blk.run (TMC.B.pushC 2 false .done : BB 6) (none, mk (pairs X ++ false :: Y) [] [] [] [] []) =
      (none, mk (pairs X ++ false :: Y) [] [false] [] [] []) := by
    simp only [TMC.B.pushC, Blk.run]; congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e1] at h1
  have h2 := movePairs_run (0 : Fin 6) [2] (by simp) (by simp) X Y none
    (mk (pairs X ++ false :: Y) [] [false] [] [] []) (by simp [mk])
  have e2 : (fun k => if k = (0 : Fin 6) then Y else if k ∈ [(2 : Fin 6)] then
      pairs X.reverse ++ mk (pairs X ++ false :: Y) [] [false] [] [] [] k
      else mk (pairs X ++ false :: Y) [] [false] [] [] [] k) = mk Y [] (pairs X.reverse ++ [false]) [] [] [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e2] at h2
  have h3 := Run.blk (pops a) (none, mk Y [] (pairs X.reverse ++ [false]) [] [] [])
  have e3 : Blk.run (pops a) (none, mk Y [] (pairs X.reverse ++ [false]) [] [] []) =
      (none, mk (Y.drop a) [] (pairs X.reverse ++ [false]) [] [] []) := by
    rw [pops_run]
    congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e3] at h3
  have h4 := moveTo_run (0 : Fin 6) [3] (by simp) (by simp) none (mk (Y.drop a) [] (pairs X.reverse ++ [false]) [] [] [])
  have e4 : moveToS (0 : Fin 6) [3] (mk (Y.drop a) [] (pairs X.reverse ++ [false]) [] [] []) =
      mk [] [] (pairs X.reverse ++ [false]) (Y.drop a).reverse [] [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e4] at h4
  have h5 := moveTo_run (3 : Fin 6) [1] (by simp) (by simp) none (mk [] [] (pairs X.reverse ++ [false]) (Y.drop a).reverse [] [])
  have e5 : moveToS (3 : Fin 6) [1] (mk [] [] (pairs X.reverse ++ [false]) (Y.drop a).reverse [] []) =
      mk [] (Y.drop a) (pairs X.reverse ++ [false]) [] [] [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e5] at h5
  have h6 := Run.blk (TMC.B.pushC 1 false .done : BB 6) (none, mk [] (Y.drop a) (pairs X.reverse ++ [false]) [] [] [])
  have e6 : Blk.run (TMC.B.pushC 1 false .done : BB 6) (none, mk [] (Y.drop a) (pairs X.reverse ++ [false]) [] [] []) =
      (none, mk [] (false :: Y.drop a) (pairs X.reverse ++ [false]) [] [] []) := by
    simp only [TMC.B.pushC, Blk.run]; congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e6] at h6
  have h7 := movePairs_run (2 : Fin 6) [1] (by simp) (by simp) X.reverse [] none
    (mk [] (false :: Y.drop a) (pairs X.reverse ++ [false]) [] [] []) (by simp [mk])
  have e7 : (fun k => if k = (2 : Fin 6) then [] else if k ∈ [(1 : Fin 6)] then
      pairs X.reverse.reverse ++ mk [] (false :: Y.drop a) (pairs X.reverse ++ [false]) [] [] [] k
      else mk [] (false :: Y.drop a) (pairs X.reverse ++ [false]) [] [] [] k) =
      mk [] (pairs X ++ false :: Y.drop a) [] [] [] [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e7] at h7
  refine ⟨_, ?_, Run.seq h1 (Run.seq h2 (Run.seq h3 (Run.seq h4 (Run.seq h5 (Run.seq h6 h7)))))⟩
  simp [mk]; omega

/-- **Drop `a` bits of the second component**, on the Bool form. -/
theorem dropB (a : ℕ) : ComputableInPolyTime EB EB (fun p : List Bool × List Bool => (p.1, p.2.drop a)) := by
  refine computableInPolyTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ (dropP a) 0 1 none
    (Equiv.refl _) (Equiv.refl _) (Polynomial.C 4 * Polynomial.X + Polynomial.C 17) (fun p => ?_)
  obtain ⟨t, ht, hr⟩ := dropP_run a p.1 p.2
  simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1]
  refine ⟨t, ?_, hr⟩
  have : (pairs p.1).length = 2 * p.1.length := length_pairs _
  simp; omega

/-- **The first `a` bits of the second component** (padded with `false` if shorter). -/
theorem takeB (a : ℕ) : ComputableInPolyTime EB (fun y : List Bool => y)
    (fun p : List Bool × List Bool => padTo (List.replicate a false) p.2) := by
  have h := TMC.Pipeline.comp sndB (TMC.Table.table_polyTime a id)
  exact h

end TMC.Split

#print axioms TMC.Split.dropB
#print axioms TMC.Split.takeB
end


-- ==== PEqualNP.TMC.Lookup
section

/-! # Looking up a bit: `(x, P) ↦ x.getD P false`

A binary down-counter (`decP`, in place on `Nat.bits`) walks `x`; the walk stops after
`min P |x|` steps, so it is polynomial even when `P` is exponentially large.
-/

namespace TMC.Lookup
open TMC Prog TMC.Add TMC.ZipNat TMC.Conv TMC.Pad PEqualNP.CircuitLowerBounds

/-! ### decrement on normalized bit lists -/

/-- What `decP` does to a raw little-endian list. -/
def decF (D : List Bool) : List Bool :=
  List.replicate (D.takeWhile (fun b => !b)).length true ++
    (if (D.dropWhile (fun b => !b)).tail = [] then [] else false :: (D.dropWhile (fun b => !b)).tail)

theorem decF_false (L : List Bool) : decF (false :: L) = true :: decF L := by
  simp [decF, List.replicate_succ]

theorem decF_inc : ∀ D : List Bool, D.getLast? ≠ some false → decF (NatOps.inc D) = D
  | [], _ => by simp [decF, NatOps.inc]
  | false :: t, h => by
      have ht : t ≠ [] := by rintro rfl; simp at h
      simp [decF, NatOps.inc, ht]
  | true :: t, h => by
      have h' : t.getLast? ≠ some false := by
        cases t with
        | nil => simp
        | cons y u => simpa [List.getLast?_cons_cons] using h
      simp only [NatOps.inc]
      rw [decF_false, decF_inc t h']

theorem bits_getLast (m : ℕ) : (Nat.bits m).getLast? ≠ some false := by
  induction m using Nat.binaryRec with
  | zero => simp
  | bit b k ih =>
    rcases Nat.eq_zero_or_pos (Nat.bit b k) with h0 | hpos
    · rw [h0]; simp
    · have hk : k ≠ 0 ∨ b = true := by
        by_contra hc; push_neg at hc; obtain ⟨rfl, hb⟩ := hc; simp [hb] at hpos
      rw [Nat.bits_append_bit _ _ (fun hk0 => by rcases hk with h | h <;> simp_all)]
      cases h : Nat.bits k with
      | nil =>
        have : k = 0 := by
          have := nu_bits k; rw [h] at this; simpa [nu] using this.symm
        rcases hk with hk | hb
        · exact absurd this hk
        · simp [hb]
      | cons y u => rw [h] at ih; simpa [List.getLast?_cons_cons] using ih

theorem decF_bits (m : ℕ) : decF (Nat.bits (m + 1)) = Nat.bits m := by
  rw [NatOps.bits_succ, decF_inc _ (bits_getLast m)]

/-! ### the decrement machine -/

variable {n : ℕ}

def dlB (X T : Fin n) : BB n := TMC.B.popA X (TMC.B.pushC T true (TMC.B.peekA X .done))

theorem dlL_run (X T : Fin n) (hXT : X ≠ T) : ∀ (D : List Bool) (S : BS n), S X = D →
    ∃ t, t ≤ 2 * D.length + 1 ∧
      Run (.whil (accSat (fun b => !b)) (.blk (dlB X T)) : BP n) ((S X).head?, S)
        ((D.dropWhile (fun b => !b)).head?, Function.update (Function.update S X (D.dropWhile (fun b => !b))) T
          (List.replicate (D.takeWhile (fun b => !b)).length true ++ S T)) t
  | [], S, h => ⟨1, le_refl _, by
      refine Run.reto (Run.whil_f (by simp [h, accSat])) ?_
      simp only [List.dropWhile_nil, List.takeWhile_nil, List.length_nil, List.replicate_zero,
        List.nil_append, h, List.head?_nil]
      rw [upd_self_of S X [] h, Function.update_eq_self]⟩
  | true :: D, S, h => ⟨1, by simp, by
      refine Run.reto (Run.whil_f (by simp [h, accSat])) ?_
      simp only [List.dropWhile_cons, List.takeWhile_cons, Bool.not_true, Bool.false_eq_true, ite_false,
        List.length_nil, List.replicate_zero, List.nil_append, h]
      rw [upd_self_of S X _ h, Function.update_eq_self]⟩
  | false :: D, S, h => by
      let S' := Function.update (Function.update S X D) T (true :: S T)
      obtain ⟨t', ht', hr⟩ := dlL_run X T hXT D S' (by simp [S', Function.update_apply, hXT])
      refine ⟨1 + t' + 1, by simp; omega, ?_⟩
      have hb : Blk.run (dlB X T) ((S X).head?, S) = ((S' X).head?, S') := by
        simp only [dlB, TMC.B.popA, TMC.B.pushC, TMC.B.peekA, Blk.run, h]
        congr 1
        · simp [S', Function.update_apply, hXT]
        · funext k; simp only [S', Function.update_apply]; split_ifs <;> simp_all
      have e : Function.update (Function.update S' X (D.dropWhile (fun b => !b))) T
            (List.replicate (D.takeWhile (fun b => !b)).length true ++ S' T) =
          Function.update (Function.update S X ((false :: D).dropWhile (fun b => !b))) T
            (List.replicate ((false :: D).takeWhile (fun b => !b)).length true ++ S T) := by
        funext k; simp only [S', Function.update_apply]
        split_ifs <;> simp_all [List.replicate_succ']
      rw [← e]
      simp only [List.dropWhile_cons, Bool.not_false, ite_true]
      exact Run.whil_t (by simp [h, accSat]) (hb ▸ Run.blk _ _) hr

/-- pop the first `true`; if the list is now nonempty, push `false` back. -/
def dtB (X : Fin n) : BB n :=
  TMC.B.popA X (TMC.B.peekA X (.branch full (TMC.B.pushC X false .done) .done))

def decP (X T : Fin n) : BP n :=
  .seq (.blk (TMC.B.peekA X .done)) (.seq (.whil (accSat (fun b => !b)) (.blk (dlB X T)))
    (.seq (.blk (dtB X)) (moveTo T [X])))

theorem decP_run (X T : Fin n) (hXT : X ≠ T) (v : Option Bool) (S : BS n) (hT : S T = []) :
    ∃ t, t ≤ 4 * (S X).length + 6 ∧
      Run (decP X T) (v, S) (none, Function.update S X (decF (S X))) t := by
  obtain ⟨D, hD⟩ : ∃ D, S X = D := ⟨_, rfl⟩
  rw [hD]
  have h1 := Run.blk (TMC.B.peekA X .done : BB n) (v, S)
  have e1 : Blk.run (TMC.B.peekA X .done : BB n) (v, S) = ((S X).head?, S) := by
    simp [TMC.B.peekA, Blk.run]
  rw [e1] at h1
  obtain ⟨t2, ht2, h2⟩ := dlL_run X T hXT D S hD
  set E := D.dropWhile (fun b => !b) with hE
  set k := (D.takeWhile (fun b => !b)).length with hk
  set S2 := Function.update (Function.update S X E) T (List.replicate k true ++ S T) with hS2
  have h3 := Run.blk (dtB X) (E.head?, S2)
  set S3 := Function.update (Function.update S X (if E.tail = [] then [] else false :: E.tail)) T
    (List.replicate k true) with hS3
  have e3 : Blk.run (dtB X) (E.head?, S2) = ((E.tail).head?, S3) := by
    simp only [dtB, TMC.B.popA, TMC.B.peekA, TMC.B.pushC, Blk.run]
    have hX2 : S2 X = E := by simp [hS2, Function.update_apply, hXT]
    rw [hX2]
    cases hEt : E.tail with
    | nil =>
      simp only [Function.update_apply, full, List.head?_nil, Option.isSome_none, cond_false]
      refine Prod.ext (by simp [hS2, hXT]) ?_
      funext j; by_cases hj : j = X <;> by_cases hj2 : j = T <;> simp_all [Function.update_apply]
    | cons y u =>
      simp only [Function.update_apply, full, List.head?_cons, Option.isSome_some, cond_true]
      refine Prod.ext (by simp [hS2, hXT]) ?_
      funext j; by_cases hj : j = X <;> by_cases hj2 : j = T <;> simp_all [Function.update_apply]
  rw [e3] at h3
  have h4 := moveTo_run T [X] (by simp [hXT.symm]) (by simp) ((E.tail).head?) S3
  have e4 : moveToS T [X] S3 = Function.update S X (decF D) := by
    funext j; simp only [moveToS, hS3, Function.update_apply, List.mem_singleton, decF, ← hE, ← hk]
    split_ifs <;> simp_all
  rw [e4] at h4
  refine ⟨_, ?_, Run.seq h1 (Run.seq h2 (Run.seq h3 h4))⟩
  have l1 : k ≤ D.length := by rw [hk]; exact (List.takeWhile_prefix _).length_le
  simp [hS3, hXT.symm]
  omega

theorem bits_len_mono {a b : ℕ} (h : a ≤ b) : (Nat.bits a).length ≤ (Nat.bits b).length := by
  rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len]; exact Nat.size_le_size h

theorem bits_succ_ne (m : ℕ) : Nat.bits (m + 1) ≠ [] := by
  intro h; have := nu_bits (m + 1); rw [h] at this; simp [nu] at this

/-! ### walking `x` with the counter -/

/-- accumulator after a check: continue iff `x` is not exhausted and the counter is nonzero. -/
def ckB : BB 6 := TMC.B.peekA 0 (.branch (accSat id) (TMC.B.peekA 4 .done) (TMC.B.clr .done))

def walkL : BP 6 :=
  .whil full (.seq (.blk (TMC.B.popA 0 (TMC.B.popA 0 .done))) (.seq (decP 4 5) (.blk ckB)))

theorem ckB_run (x : List Bool) (m : ℕ) (v : Option Bool) (S : BS 6) (h0 : S 0 = pairs x ++ [false])
    (h4 : S 4 = Nat.bits m) :
    Blk.run ckB (v, S) = ((if x = [] then none else (Nat.bits m).head?), S) := by
  cases x with
  | nil => simp [ckB, TMC.B.peekA, TMC.B.clr, Blk.run, h0, pairs, accSat]
  | cons b t => simp [ckB, TMC.B.peekA, Blk.run, h0, h4, pairs, accSat]

theorem walk_run : ∀ (x : List Bool) (m : ℕ) (S : BS 6), S 0 = pairs x ++ [false] → S 4 = Nat.bits m →
    S 5 = [] →
    ∃ t, t ≤ x.length * (4 * (Nat.bits m).length + 12) + 1 ∧
      Run walkL ((if x = [] then none else (Nat.bits m).head?), S)
        (none, Function.update (Function.update S 0 (pairs (x.drop m) ++ [false])) 4
          (Nat.bits (m - x.length))) t
  | [], m, S, h0, h4, _ => ⟨1, by simp, by
      refine Run.reto (Run.whil_f (by simp [full])) ?_
      simp only [List.drop_nil, List.length_nil, Nat.sub_zero]
      rw [upd_self_of S 0 _ (by simpa [pairs] using h0), upd_self_of S 4 _ h4]; simp⟩
  | b :: x, 0, S, h0, h4, _ => ⟨1, by simp, by
      refine Run.reto (Run.whil_f (by simp [full])) ?_
      simp only [List.drop_zero, Nat.zero_sub]
      rw [upd_self_of S 0 _ h0, upd_self_of S 4 _ h4]; simp⟩
  | b :: x, m + 1, S, h0, h4, h5 => by
      have h0' : S 0 = true :: b :: (pairs x ++ [false]) := by simpa [pairs] using h0
      let S1 := Function.update S 0 (pairs x ++ [false])
      have h1 := Run.blk (TMC.B.popA 0 (TMC.B.popA 0 .done) : BB 6) ((Nat.bits (m + 1)).head?, S)
      have e1 : Blk.run (TMC.B.popA 0 (TMC.B.popA 0 .done) : BB 6) ((Nat.bits (m + 1)).head?, S) = (some b, S1) := by
        simp only [TMC.B.popA, Blk.run]
        refine Prod.ext (by simp [h0']) ?_
        funext k; simp only [S1, Function.update_apply]; split_ifs <;> simp_all
      rw [e1] at h1
      obtain ⟨t2, ht2, h2⟩ := decP_run (4 : Fin 6) 5 (by decide) (some b) S1 (by simp [S1, h5])
      have hS14 : S1 4 = Nat.bits (m + 1) := by simp [S1, h4]
      rw [hS14, decF_bits] at h2
      rw [hS14] at ht2
      let S2 := Function.update S1 4 (Nat.bits m)
      have h3 := Run.blk ckB (none, S2)
      rw [ckB_run x m none S2 (by simp [S2, S1]) (by simp [S2])] at h3
      obtain ⟨t4, ht4, h4'⟩ := walk_run x m S2 (by simp [S2, S1]) (by simp [S2]) (by simp [S2, S1, h5])
      have e : Function.update (Function.update S2 0 (pairs (x.drop m) ++ [false])) 4 (Nat.bits (m - x.length)) =
          Function.update (Function.update S 0 (pairs ((b :: x).drop (m + 1)) ++ [false])) 4
            (Nat.bits (m + 1 - (b :: x).length)) := by
        simp only [List.drop_succ_cons, List.length_cons, Nat.add_sub_add_right]
        funext k; simp only [S2, S1, Function.update_apply]; split_ifs <;> simp_all
      rw [e] at h4'
      have hne : (Nat.bits (m + 1)).head?.isSome := by
        cases hb : Nat.bits (m + 1) with
        | nil => exact absurd hb (bits_succ_ne m)
        | cons y u => simp
      refine ⟨_, ?_, Run.whil_t (by simpa [full] using hne) (Run.seq h1 (Run.seq h2 h3)) h4'⟩
      have lm := bits_len_mono (Nat.le_succ m)
      simp only [List.length_cons]
      nlinarith

/-! ### the lookup machine -/

def finB : BB 6 :=
  TMC.B.popA 0 (.branch (accSat id) (TMC.B.popA 0 (TMC.B.pushA 1 .done)) (TMC.B.pushC 1 false .done))

theorem finB_run (D : List Bool) (v : Option Bool) (S : BS 6) (h0 : S 0 = pairs D ++ [false]) :
    ∃ v' W, W.length ≤ 2 * D.length + 1 ∧
      Blk.run finB (v, S) = (v', Function.update (Function.update S 0 W) 1 (D.head?.getD false :: S 1)) := by
  cases D with
  | nil =>
    refine ⟨some false, [], by simp, ?_⟩
    simp only [finB, TMC.B.popA, TMC.B.pushC, Blk.run, h0]
    simp [pairs, accSat]
  | cons c r =>
    refine ⟨some c, pairs r ++ [false], by simp [length_pairs], ?_⟩
    simp only [finB, TMC.B.popA, TMC.B.pushA, Blk.run, h0]
    simp [pairs, accSat]

def lkP : BP 6 :=
  .seq (.blk (TMC.B.pushC 2 false .done)) (.seq (movePairs 0 [2]) (.seq (moveTo 0 [3]) (.seq (moveTo 3 [4])
  (.seq (.blk (TMC.B.pushC 0 false .done)) (.seq (movePairs 2 [0]) (.seq (.blk ckB) (.seq walkL
  (.seq (.blk finB) (.seq (moveTo 0 []) (moveTo 4 []))))))))))

theorem lkP_run (x : List Bool) (m : ℕ) : ∃ t,
    t ≤ x.length * (4 * (Nat.bits m).length + 12) + 10 * x.length + 8 * (Nat.bits m).length + 30 ∧
    Run lkP (none, mk (pairs x ++ false :: Nat.bits m) [] [] [] [] [])
      (none, mk [] [x.getD m false] [] [] [] []) t := by
  set B := Nat.bits m with hB
  have h1 := Run.blk (TMC.B.pushC 2 false .done : BB 6) (none, mk (pairs x ++ false :: B) [] [] [] [] [])
  have e1 : Blk.run (TMC.B.pushC 2 false .done : BB 6) (none, mk (pairs x ++ false :: B) [] [] [] [] []) =
      (none, mk (pairs x ++ false :: B) [] [false] [] [] []) := by
    simp only [TMC.B.pushC, Blk.run]; congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e1] at h1
  have h2 := movePairs_run (0 : Fin 6) [2] (by simp) (by simp) x B none
    (mk (pairs x ++ false :: B) [] [false] [] [] []) (by simp [mk])
  have e2 : (fun k => if k = (0 : Fin 6) then B else if k ∈ [(2 : Fin 6)] then
      pairs x.reverse ++ mk (pairs x ++ false :: B) [] [false] [] [] [] k
      else mk (pairs x ++ false :: B) [] [false] [] [] [] k) = mk B [] (pairs x.reverse ++ [false]) [] [] [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e2] at h2
  have h3 := moveTo_run (0 : Fin 6) [3] (by simp) (by simp) none (mk B [] (pairs x.reverse ++ [false]) [] [] [])
  have e3 : moveToS (0 : Fin 6) [3] (mk B [] (pairs x.reverse ++ [false]) [] [] []) =
      mk [] [] (pairs x.reverse ++ [false]) B.reverse [] [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e3] at h3
  have h4 := moveTo_run (3 : Fin 6) [4] (by simp) (by simp) none (mk [] [] (pairs x.reverse ++ [false]) B.reverse [] [])
  have e4 : moveToS (3 : Fin 6) [4] (mk [] [] (pairs x.reverse ++ [false]) B.reverse [] []) =
      mk [] [] (pairs x.reverse ++ [false]) [] B [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e4] at h4
  have h5 := Run.blk (TMC.B.pushC 0 false .done : BB 6) (none, mk [] [] (pairs x.reverse ++ [false]) [] B [])
  have e5 : Blk.run (TMC.B.pushC 0 false .done : BB 6) (none, mk [] [] (pairs x.reverse ++ [false]) [] B []) =
      (none, mk [false] [] (pairs x.reverse ++ [false]) [] B []) := by
    simp only [TMC.B.pushC, Blk.run]; congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e5] at h5
  have h6 := movePairs_run (2 : Fin 6) [0] (by simp) (by simp) x.reverse [] none
    (mk [false] [] (pairs x.reverse ++ [false]) [] B []) (by simp [mk])
  have e6 : (fun k => if k = (2 : Fin 6) then [] else if k ∈ [(0 : Fin 6)] then
      pairs x.reverse.reverse ++ mk [false] [] (pairs x.reverse ++ [false]) [] B [] k
      else mk [false] [] (pairs x.reverse ++ [false]) [] B [] k) = mk (pairs x ++ [false]) [] [] [] B [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e6] at h6
  have h7 := Run.blk ckB (none, mk (pairs x ++ [false]) [] [] [] B [])
  rw [ckB_run x m none _ (by simp [mk]) (by simp [mk, hB])] at h7
  obtain ⟨t8, ht8, h8⟩ := walk_run x m (mk (pairs x ++ [false]) [] [] [] B []) (by simp [mk]) (by simp [mk, hB]) (by simp [mk])
  rw [← hB] at h8 ht8
  have e8 : Function.update (Function.update (mk (pairs x ++ [false]) [] [] [] B []) 0 (pairs (x.drop m) ++ [false])) 4
      (Nat.bits (m - x.length)) = mk (pairs (x.drop m) ++ [false]) [] [] [] (Nat.bits (m - x.length)) [] := by
    funext k; fin_cases k <;> simp [mk, Function.update_apply]
  rw [e8] at h8
  obtain ⟨v9, W, lW, e9⟩ := finB_run (x.drop m) none (mk (pairs (x.drop m) ++ [false]) [] [] [] (Nat.bits (m - x.length)) [])
    (by simp [mk])
  have h9 := Run.blk finB (none, mk (pairs (x.drop m) ++ [false]) [] [] [] (Nat.bits (m - x.length)) [])
  rw [e9] at h9
  have hg : (x.drop m).head?.getD false = x.getD m false := by
    simp [List.head?_drop, List.getD_eq_getElem?_getD]
  have e9' : Function.update (Function.update (mk (pairs (x.drop m) ++ [false]) [] [] [] (Nat.bits (m - x.length)) []) 0 W) 1
      ((x.drop m).head?.getD false :: mk (pairs (x.drop m) ++ [false]) [] [] [] (Nat.bits (m - x.length)) [] 1) =
      mk W [x.getD m false] [] [] (Nat.bits (m - x.length)) [] := by
    funext k; fin_cases k <;> simp [mk, Function.update_apply, hg]
  rw [e9'] at h9
  have h10 := moveTo_run (0 : Fin 6) [] (by simp) (by simp) v9 (mk W [x.getD m false] [] [] (Nat.bits (m - x.length)) [])
  have e10 : moveToS (0 : Fin 6) [] (mk W [x.getD m false] [] [] (Nat.bits (m - x.length)) []) =
      mk [] [x.getD m false] [] [] (Nat.bits (m - x.length)) [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e10] at h10
  have h11 := moveTo_run (4 : Fin 6) [] (by simp) (by simp) none (mk [] [x.getD m false] [] [] (Nat.bits (m - x.length)) [])
  have e11 : moveToS (4 : Fin 6) [] (mk [] [x.getD m false] [] [] (Nat.bits (m - x.length)) []) =
      mk [] [x.getD m false] [] [] [] [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e11] at h11
  refine ⟨_, ?_, Run.seq h1 (Run.seq h2 (Run.seq h3 (Run.seq h4 (Run.seq h5 (Run.seq h6 (Run.seq h7
    (Run.seq h8 (Run.seq h9 (Run.seq h10 h11)))))))))⟩
  have ld : (x.drop m).length ≤ x.length := by simp
  have lb := bits_len_mono (Nat.sub_le m x.length)
  rw [← hB] at lb
  simp [mk]
  nlinarith

/-- **Bit lookup**: `(x, m) ↦ x.getD m false`, input `pairs x ++ false :: Nat.bits m`. Polynomial even
for exponentially large `m` (the walk stops when `x` is exhausted). -/
theorem lookup_polyTime : PEqualNP.Library.ComputableInPolyTime
    (fun p : List Bool × ℕ => pairs p.1 ++ false :: Nat.bits p.2) Computability.encodeBool
    (fun p => p.1.getD p.2 false) := by
  refine computableInPolyTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ lkP 0 1 none
    (Equiv.refl _) (Equiv.refl _) (Polynomial.C 4 * Polynomial.X ^ 2 + Polynomial.C 20 * Polynomial.X + Polynomial.C 31)
    (fun p => ?_)
  obtain ⟨t, ht, hr⟩ := lkP_run p.1 p.2
  simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1]
  refine ⟨t, ?_, hr⟩
  have : (pairs p.1).length = 2 * p.1.length := length_pairs _
  simp; nlinarith

end TMC.Lookup

#print axioms TMC.Lookup.lookup_polyTime
end


-- ==== PEqualNP.TMC.Poly
section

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
end


-- ==== PEqualNP.TMC.BoolKit
section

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
end


-- ==== PEqualNP.TMC.NumKit
section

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
end


-- ==== PEqualNP.TMC.Fst
section

/-! # First component on the Bool form: `pairs x ++ false :: y ↦ pairs x ++ [false]` -/

namespace TMC.Fst
open TMC Prog TMC.Add TMC.ZipNat TMC.Conv TMC.Pad PEqualNP.CircuitLowerBounds

def fstP : BP 6 :=
  .seq (.blk (TMC.B.pushC 2 false .done)) (.seq (movePairs 0 [2]) (.seq (moveTo 0 [])
    (.seq (.blk (TMC.B.pushC 1 false .done)) (movePairs 2 [1]))))

theorem fstP_run (x y : List Bool) :
    Run fstP (none, mk (pairs x ++ false :: y) [] [] [] [] [])
      (none, mk [] (pairs x ++ [false]) [] [] [] []) (4 * x.length + 2 * y.length + 10) := by
  have h1 := Run.blk (TMC.B.pushC 2 false .done : BB 6) (none, mk (pairs x ++ false :: y) [] [] [] [] [])
  have e1 : Blk.run (TMC.B.pushC 2 false .done : BB 6) (none, mk (pairs x ++ false :: y) [] [] [] [] []) =
      (none, mk (pairs x ++ false :: y) [] [false] [] [] []) := by
    simp only [TMC.B.pushC, Blk.run]; congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e1] at h1
  have h2 := movePairs_run (0 : Fin 6) [2] (by simp) (by simp) x y none
    (mk (pairs x ++ false :: y) [] [false] [] [] []) (by simp [mk])
  have e2 : (fun k => if k = (0 : Fin 6) then y else if k ∈ [(2 : Fin 6)] then
      pairs x.reverse ++ mk (pairs x ++ false :: y) [] [false] [] [] [] k
      else mk (pairs x ++ false :: y) [] [false] [] [] [] k) = mk y [] (pairs x.reverse ++ [false]) [] [] [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e2] at h2
  have h3 := moveTo_run (0 : Fin 6) [] (by simp) (by simp) none (mk y [] (pairs x.reverse ++ [false]) [] [] [])
  have e3 : moveToS (0 : Fin 6) [] (mk y [] (pairs x.reverse ++ [false]) [] [] []) =
      mk [] [] (pairs x.reverse ++ [false]) [] [] [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e3] at h3
  have h4 := Run.blk (TMC.B.pushC 1 false .done : BB 6) (none, mk [] [] (pairs x.reverse ++ [false]) [] [] [])
  have e4 : Blk.run (TMC.B.pushC 1 false .done : BB 6) (none, mk [] [] (pairs x.reverse ++ [false]) [] [] []) =
      (none, mk [] [false] (pairs x.reverse ++ [false]) [] [] []) := by
    simp only [TMC.B.pushC, Blk.run]; congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e4] at h4
  have h5 := movePairs_run (2 : Fin 6) [1] (by simp) (by simp) x.reverse [] none
    (mk [] [false] (pairs x.reverse ++ [false]) [] [] []) (by simp [mk])
  have e5 : (fun k => if k = (2 : Fin 6) then [] else if k ∈ [(1 : Fin 6)] then
      pairs x.reverse.reverse ++ mk [] [false] (pairs x.reverse ++ [false]) [] [] [] k
      else mk [] [false] (pairs x.reverse ++ [false]) [] [] [] k) = mk [] (pairs x ++ [false]) [] [] [] [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e5] at h5
  have h := Run.seq h1 (Run.seq h2 (Run.seq h3 (Run.seq h4 h5)))
  have et : 1 + (2 * x.length + 3 + (2 * (mk y [] (pairs x.reverse ++ [false]) [] [] [] 0).length + 2 +
      (1 + (2 * x.reverse.length + 3)))) = 4 * x.length + 2 * y.length + 10 := by simp [mk]; ring
  rw [et] at h
  exact h

theorem fstB : PEqualNP.Library.ComputableInPolyTime
    (fun p : List Bool × List Bool => pairs p.1 ++ false :: p.2) (fun r : List Bool => r)
    (fun p => pairs p.1 ++ [false]) := by
  refine computableInPolyTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ fstP 0 1 none
    (Equiv.refl _) (Equiv.refl _) (Polynomial.C 2 * Polynomial.X + Polynomial.C 10) (fun p => ?_)
  simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1]
  refine ⟨_, ?_, fstP_run p.1 p.2⟩
  have : (pairs p.1).length = 2 * p.1.length := length_pairs _
  simp; omega

end TMC.Fst

#print axioms TMC.Fst.fstB
end


-- ==== PEqualNP.TMC.Succ
section

/-! # Succinct tableau: encoding layer -/

namespace TMC.Succ

/-- `s` as `b` bits, least significant first. -/
def tb : ℕ → ℕ → List Bool
  | _, 0 => []
  | s, b + 1 => (s % 2 == 1) :: tb (s / 2) b

/-- read `b` bits (least significant first) from a bit function. -/
def dv (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | b + 1 => 2 * dv (fun m => f (m + 1)) b + (if f 0 then 1 else 0)

theorem dv_congr : ∀ (b : ℕ) (f f' : ℕ → Bool), (∀ o < b, f o = f' o) → dv f b = dv f' b
  | 0, _, _, _ => rfl
  | b + 1, f, f', h => by
      simp only [dv]
      rw [dv_congr b (fun m => f (m + 1)) (fun m => f' (m + 1)) (fun o ho => h (o + 1) (by omega)),
        h 0 (by omega)]

theorem dv_tb : ∀ (b s : ℕ), dv (fun o => (tb s b).getD o false) b = s % 2 ^ b
  | 0, s => by simp [dv, Nat.mod_one]
  | b + 1, s => by
      simp only [dv, tb]
      have ih := dv_tb b (s / 2)
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      rw [ih]
      have h2 : s % 2 < 2 := Nat.mod_lt _ (by norm_num)
      have : (if (s % 2 == 1) = true then 1 else 0) = s % 2 := by
        rcases Nat.mod_two_eq_zero_or_one s with h | h <;> simp [h]
      rw [this, pow_succ, mul_comm (2 ^ b) 2, Nat.mod_mul]
      omega

theorem length_tb : ∀ b s, (tb s b).length = b
  | 0, _ => rfl
  | b + 1, s => by simp [tb, length_tb b]

theorem tb_getD_ge (s b o : ℕ) (h : b ≤ o) : (tb s b).getD o false = false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [length_tb]; exact h)]; rfl

theorem dv_tb_eq {b s : ℕ} (hs : s < 2 ^ b) : dv (fun o => (tb s b).getD o false) b = s := by
  rw [dv_tb, Nat.mod_eq_of_lt hs]

theorem lt_two_pow_self' (s : ℕ) : s < 2 ^ s := Nat.lt_two_pow_self

theorem bits_len_le_iff (m N : ℕ) : (Nat.bits m).length ≤ N ↔ m < 2 ^ N := by
  rw [Nat.size_eq_bits_len]; exact Nat.size_le

theorem nu_idx (I : List Bool) (m : ℕ) (h : m < 2 ^ I.length) :
    TMC.Pad.nu (TMC.Pad.padTo I (Nat.bits m)) = m :=
  TMC.Pad.nu_padTo_bits I m ((bits_len_le_iff _ _).2 h)

section layout
variable (k q g : ℕ)

/-- one tableau cell: witness bits first, then blocks of `B = (q+2) + k (g+3)` bits per step. -/
def cell (w : List Bool) (st : ℕ → Fin (q + 2)) (wr : Fin k → ℕ → Fin (g + 3)) (n m : ℕ) : Bool :=
  if m < 2 ^ n then w.getD m false else
  if (m - 2 ^ n) % (q + 2 + k * (g + 3)) < q + 2 then
    (tb (st ((m - 2 ^ n) / (q + 2 + k * (g + 3)))).val (q + 2)).getD ((m - 2 ^ n) % (q + 2 + k * (g + 3))) false
  else if h : ((m - 2 ^ n) % (q + 2 + k * (g + 3)) - (q + 2)) / (g + 3) < k then
    (tb (wr ⟨_, h⟩ ((m - 2 ^ n) / (q + 2 + k * (g + 3)))).val (g + 3)).getD
      (((m - 2 ^ n) % (q + 2 + k * (g + 3)) - (q + 2)) % (g + 3)) false
  else false

theorem cell_st (w st wr) (n t o : ℕ) (ho : o < q + 2) :
    cell k q g w st wr n (2 ^ n + t * (q + 2 + k * (g + 3)) + o) = (tb (st t).val (q + 2)).getD o false := by
  have hB : 0 < q + 2 + k * (g + 3) := by omega
  have e : 2 ^ n + t * (q + 2 + k * (g + 3)) + o - 2 ^ n = o + (q + 2 + k * (g + 3)) * t := by ring_nf; omega
  have hm : o % (q + 2 + k * (g + 3)) = o := Nat.mod_eq_of_lt (by omega)
  have hd : o / (q + 2 + k * (g + 3)) = 0 := Nat.div_eq_of_lt (by omega)
  simp only [cell, e, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hB, hm, hd, zero_add, ho, if_true]
  rw [if_neg (by omega)]

theorem cell_wr (w st wr) (n t : ℕ) (j : Fin k) (o : ℕ) (ho : o < g + 3) :
    cell k q g w st wr n (2 ^ n + t * (q + 2 + k * (g + 3)) + (q + 2 + (j.val * (g + 3) + o))) =
      (tb (wr j t).val (g + 3)).getD o false := by
  have hB : 0 < q + 2 + k * (g + 3) := by omega
  have hjk : j.val * (g + 3) + o < k * (g + 3) := by
    have := j.isLt
    calc j.val * (g + 3) + o < j.val * (g + 3) + (g + 3) := by omega
      _ = (j.val + 1) * (g + 3) := by ring
      _ ≤ k * (g + 3) := Nat.mul_le_mul_right _ this
  have e : 2 ^ n + t * (q + 2 + k * (g + 3)) + (q + 2 + (j.val * (g + 3) + o)) - 2 ^ n =
      (q + 2 + (j.val * (g + 3) + o)) + (q + 2 + k * (g + 3)) * t := by ring_nf; omega
  have hm : (q + 2 + (j.val * (g + 3) + o)) % (q + 2 + k * (g + 3)) = q + 2 + (j.val * (g + 3) + o) :=
    Nat.mod_eq_of_lt (by omega)
  have hd : (q + 2 + (j.val * (g + 3) + o)) / (q + 2 + k * (g + 3)) = 0 := Nat.div_eq_of_lt (by omega)
  have hj : (j.val * (g + 3) + o) / (g + 3) = j.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ho, zero_add]
  have ho' : (j.val * (g + 3) + o) % (g + 3) = o := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ho]
  have hsub : q + 2 + (j.val * (g + 3) + o) - (q + 2) = j.val * (g + 3) + o := by omega
  simp only [cell, e, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hB, hm, hd, zero_add, hsub]
  rw [if_neg (by omega), if_neg (by omega), dif_pos (by rw [hj]; exact j.isLt)]
  simp only [hj, ho']

theorem cell_w (w st wr) (n m : ℕ) (hm : m < 2 ^ n) : cell k q g w st wr n m = w.getD m false := by
  simp [cell, hm]

end layout

section main
variable (k q g c : ℕ) (δ : Fin (q + 2) → (Fin k → Fin (g + 3)) → Fin (q + 2) × (Fin k → Fin (g + 3)))
  (P Q : ℕ × ℕ × ℕ → ℕ)

def TT (n : ℕ) : ℕ := 2 ^ n * (n + 1) ^ c + c

def aR : ℕ := 2 * (q + 2) + 2 * (k * (g + 3)) + 1

/-- tableau address of read `l` at step `t`. -/
def addr (l n t : ℕ) : ℕ :=
  if l < q + 2 then 2 ^ n + t * (q + 2 + k * (g + 3)) + l
  else if l < 2 * (q + 2) then 2 ^ n + (t + 1) * (q + 2 + k * (g + 3)) + (l - (q + 2))
  else if l < 2 * (q + 2) + k * (g + 3) then
    2 ^ n + t * (q + 2 + k * (g + 3)) + (q + 2 + (l - 2 * (q + 2)))
  else if l < 2 * (q + 2) + 2 * (k * (g + 3)) then
    2 ^ n + (Q ((l - 2 * (q + 2) - k * (g + 3)) / (g + 3), n, t) - 1) * (q + 2 + k * (g + 3)) +
      (q + 2 + (l - 2 * (q + 2) - k * (g + 3)))
  else P (0, n, t) - n

def stD (R : ℕ → Bool) (off : ℕ) : Fin (q + 2) :=
  ⟨dv (fun o => R (off + o)) (q + 2) % (q + 2), Nat.mod_lt _ (by omega)⟩

def wrD (R : ℕ → Bool) (off : ℕ) : Fin (g + 3) :=
  ⟨dv (fun o => R (off + o)) (g + 3) % (g + 3), Nat.mod_lt _ (by omega)⟩

def symOf (R : ℕ → Bool) (qz : ℕ → Bool) (pltn plt inb : Bool) (j : Fin k) : Fin (g + 3) :=
  if qz j.val = true then
    (if j.val = 0 ∧ plt = true then (if (if pltn = true then inb else R (aR k q g - 1)) = true then 2 else 1) else 0)
  else wrD g R (2 * (q + 2) + k * (g + 3) + j.val * (g + 3))

def core (R : ℕ → Bool) (gt eqT z0 : Bool) (qz : ℕ → Bool) (pltn plt inb : Bool) : Bool :=
  if gt = true then true else if eqT = true then decide (stD q R 0 = 1) else
  decide ((z0 = true → stD q R 0 = 0) ∧
    stD q R (q + 2) = (δ (stD q R 0) (symOf k q g R qz pltn plt inb)).1 ∧
    ∀ j : Fin k, wrD g R (2 * (q + 2) + j.val * (g + 3)) = (δ (stD q R 0) (symOf k q g R qz pltn plt inb)).2 j)

/-- the checker, as a function. -/
def chkM (p : List Bool × List Bool) : Bool :=
  core k q g δ (fun l => p.2.getD l false)
    (decide (TT c p.1.length < TMC.Pad.nu (p.2.drop (aR k q g))))
    (decide (TMC.Pad.nu (p.2.drop (aR k q g)) = TT c p.1.length))
    (decide (TMC.Pad.nu (p.2.drop (aR k q g)) = 0))
    (fun j => decide (Q (j, p.1.length, TMC.Pad.nu (p.2.drop (aR k q g))) = 0))
    (decide (P (0, p.1.length, TMC.Pad.nu (p.2.drop (aR k q g))) < p.1.length))
    (decide (P (0, p.1.length, TMC.Pad.nu (p.2.drop (aR k q g))) < p.1.length + 2 ^ p.1.length))
    (p.1.getD (P (0, p.1.length, TMC.Pad.nu (p.2.drop (aR k q g)))) false)

theorem room (B : ℕ) (hB : 1 ≤ B) (n : ℕ) :
    2 ^ n + (TT c n + 1) * B ≤ 2 ^ (n + (2 * c + B + 1) * (Nat.log 2 (n + 2) + 1)) := by
  have hL : n + 2 < 2 ^ (Nat.log 2 (n + 2) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hpow : ∀ e, (n + 2) ^ e ≤ 2 ^ (e * (Nat.log 2 (n + 2) + 1)) := fun e => by
    rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left hL.le e
  have h2 : ∀ e, 2 ^ e ≤ (n + 2) ^ e := fun e => Nat.pow_le_pow_left (by omega) e
  set A := 2 ^ n with hA
  set X := (n + 2) ^ c with hX
  have hA1 : 1 ≤ A := Nat.one_le_two_pow
  have hX1 : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
  have hX2 : (n + 1) ^ c ≤ X := Nat.pow_le_pow_left (by omega) c
  have hc : c + 2 ≤ (n + 2) ^ (c + 1) := le_trans (Nat.lt_two_pow_self (n := c + 1)) (h2 _)
  have hBb : B + 1 ≤ (n + 2) ^ B := le_trans (Nat.lt_two_pow_self (n := B)) (h2 _)
  have hZ : X + c + 1 ≤ X * (c + 2) := by nlinarith
  have step1 : A + (TT c n + 1) * B ≤ A * (X * (c + 2)) * (B + 1) := by
    have : TT c n + 1 ≤ A * (X + c + 1) := by
      simp only [TT]; rw [← hA]; nlinarith [Nat.mul_le_mul_left A hX2]
    have h3 : A * (X + c + 1) ≤ A * (X * (c + 2)) := Nat.mul_le_mul_left _ hZ
    have h4 : 1 ≤ X * (c + 2) := by nlinarith
    nlinarith [Nat.mul_le_mul_right B (le_trans this h3)]
  have step2 : X * (c + 2) * (B + 1) ≤ (n + 2) ^ (2 * c + B + 1) := by
    have : (n + 2) ^ (2 * c + B + 1) = X * (n + 2) ^ (c + 1) * (n + 2) ^ B := by
      rw [hX, ← pow_add, ← pow_add]; congr 1; ring
    rw [this]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hc) hBb
  calc A + (TT c n + 1) * B ≤ A * (X * (c + 2)) * (B + 1) := step1
    _ = A * (X * (c + 2) * (B + 1)) := by ring
    _ ≤ A * (n + 2) ^ (2 * c + B + 1) := Nat.mul_le_mul_left _ step2
    _ ≤ A * 2 ^ ((2 * c + B + 1) * (Nat.log 2 (n + 2) + 1)) := Nat.mul_le_mul_left _ (hpow _)
    _ = 2 ^ (n + (2 * c + B + 1) * (Nat.log 2 (n + 2) + 1)) := by rw [hA, ← pow_add]

theorem jlt {k g : ℕ} (j : Fin k) (o : ℕ) (ho : o < g + 3) : j.val * (g + 3) + o < k * (g + 3) := by
  have := j.isLt
  calc j.val * (g + 3) + o < j.val * (g + 3) + (g + 3) := by omega
    _ = (j.val + 1) * (g + 3) := by ring
    _ ≤ k * (g + 3) := Nat.mul_le_mul_right _ this

theorem addr_st (n t o : ℕ) (ho : o < q + 2) :
    addr k q g P Q o n t = 2 ^ n + t * (q + 2 + k * (g + 3)) + o := by
  simp [addr, ho]

theorem addr_st1 (n t o : ℕ) (ho : o < q + 2) :
    addr k q g P Q (q + 2 + o) n t = 2 ^ n + (t + 1) * (q + 2 + k * (g + 3)) + o := by
  simp only [addr]; rw [if_neg (by omega), if_pos (by omega)]; congr 1; omega

theorem addr_wr (n t : ℕ) (j : Fin k) (o : ℕ) (ho : o < g + 3) :
    addr k q g P Q (2 * (q + 2) + (j.val * (g + 3) + o)) n t =
      2 ^ n + t * (q + 2 + k * (g + 3)) + (q + 2 + (j.val * (g + 3) + o)) := by
  have := jlt j o ho
  simp only [addr]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; congr 2; omega

theorem addr_wq (n t : ℕ) (j : Fin k) (o : ℕ) (ho : o < g + 3) :
    addr k q g P Q (2 * (q + 2) + k * (g + 3) + (j.val * (g + 3) + o)) n t =
      2 ^ n + (Q (j.val, n, t) - 1) * (q + 2 + k * (g + 3)) + (q + 2 + (j.val * (g + 3) + o)) := by
  have := jlt j o ho
  have hj : (j.val * (g + 3) + o) / (g + 3) = j.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ho, zero_add]
  have e : 2 * (q + 2) + k * (g + 3) + (j.val * (g + 3) + o) - 2 * (q + 2) - k * (g + 3) = j.val * (g + 3) + o := by
    omega
  simp only [addr]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), e, hj]

theorem addr_w (n t : ℕ) : addr k q g P Q (aR k q g - 1) n t = P (0, n, t) - n := by
  have e : aR k q g - 1 = 2 * (q + 2) + 2 * (k * (g + 3)) := by simp [aR]
  rw [e]; simp only [addr]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem stD_eq (R : ℕ → Bool) (off : ℕ) (s : Fin (q + 2))
    (h : ∀ o < q + 2, R (off + o) = (tb s.val (q + 2)).getD o false) : stD q R off = s := by
  apply Fin.ext
  simp only [stD]
  rw [dv_congr _ _ _ h, dv_tb_eq (lt_trans s.isLt Nat.lt_two_pow_self), Nat.mod_eq_of_lt s.isLt]

theorem wrD_eq (R : ℕ → Bool) (off : ℕ) (s : Fin (g + 3))
    (h : ∀ o < g + 3, R (off + o) = (tb s.val (g + 3)).getD o false) : wrD g R off = s := by
  apply Fin.ext
  simp only [wrD]
  rw [dv_congr _ _ _ h, dv_tb_eq (lt_trans s.isLt Nat.lt_two_pow_self), Nat.mod_eq_of_lt s.isLt]

theorem stD_congr (R R' : ℕ → Bool) (off off' : ℕ) (h : ∀ o < q + 2, R (off + o) = R' (off' + o)) :
    stD q R off = stD q R' off' := by
  apply Fin.ext; simp only [stD]; rw [dv_congr _ _ _ h]

theorem wrD_congr (R R' : ℕ → Bool) (off off' : ℕ) (h : ∀ o < g + 3, R (off + o) = R' (off' + o)) :
    wrD g R off = wrD g R' off' := by
  apply Fin.ext; simp only [wrD]; rw [dv_congr _ _ _ h]

theorem nu_lt : ∀ l : List Bool, TMC.Pad.nu l < 2 ^ l.length
  | [] => by simp [TMC.Pad.nu]
  | b :: r => by
      have := nu_lt r
      simp only [TMC.Pad.nu, List.foldr_cons, List.length_cons, pow_succ] at this ⊢
      split <;> omega

/-- the statement's symbol function. -/
def symS (x w : List Bool) (wr : Fin k → ℕ → Fin (g + 3)) (t : ℕ) (j : Fin k) : Fin (g + 3) :=
  if Q (j, x.length, t) = 0 then
    (if j.val = 0 ∧ P (j, x.length, t) < x.length + 2 ^ x.length then
      (if (x ++ w).getD (P (j, x.length, t)) false = true then 2 else 1) else 0)
  else wr j (Q (j, x.length, t) - 1)

def RunP (x w : List Bool) (st : ℕ → Fin (q + 2)) (wr : Fin k → ℕ → Fin (g + 3)) : Prop :=
  st 0 = 0 ∧ st (TT c x.length) = 1 ∧ ∀ t < TT c x.length,
    st (t + 1) = (δ (st t) (symS k g P Q x w wr t)).1 ∧ ∀ j, wr j t = (δ (st t) (symS k g P Q x w wr t)).2 j

/-- the reads of `chk` for index `i`. -/
def rd (tab x i : List Bool) : List Bool :=
  (List.range (aR k q g)).map (fun l =>
    tab.getD (TMC.Pad.nu (TMC.Pad.padTo i (Nat.bits (addr k q g P Q l x.length (TMC.Pad.nu i))))) false)

theorem rd_getD (tab x i : List Bool) (l : ℕ) (hl : l < aR k q g) :
    (rd k q g P Q tab x i ++ i).getD l false =
      tab.getD (TMC.Pad.nu (TMC.Pad.padTo i (Nat.bits (addr k q g P Q l x.length (TMC.Pad.nu i))))) false := by
  rw [List.getD_append _ _ _ _ (by simp [rd, hl])]
  simp [rd, List.getD_eq_getElem?_getD, hl]

theorem rd_drop (tab x i : List Bool) : (rd k q g P Q tab x i ++ i).drop (aR k q g) = i := by
  rw [List.drop_append_of_le_length (by simp [rd])]; simp [rd]

theorem rd_in (tab x i : List Bool) (l : ℕ) (hl : l < aR k q g)
    (ha : addr k q g P Q l x.length (TMC.Pad.nu i) < 2 ^ i.length) :
    (rd k q g P Q tab x i ++ i).getD l false = tab.getD (addr k q g P Q l x.length (TMC.Pad.nu i)) false := by
  rw [rd_getD k q g P Q tab x i l hl, nu_idx _ _ ha]

theorem tab_getD (w : List Bool) (st wr) (n N m : ℕ) (hm : m < 2 ^ N) :
    ((List.range (2 ^ N)).map (cell k q g w st wr n)).getD m false = cell k q g w st wr n m := by
  simp [List.getD_eq_getElem?_getD, hm]

/-- **(→)**: an accepting run gives a tableau that `chk` accepts at every index. -/
theorem fwd (x w : List Bool) (hw : w.length = 2 ^ x.length) (st : ℕ → Fin (q + 2))
    (wr : Fin k → ℕ → Fin (g + 3)) (hrun : RunP k q g c δ P Q x w st wr)
    (hQ : ∀ (j : ℕ) t, Q (j, x.length, t) ≤ t) (i : List Bool)
    (hN : 2 ^ x.length + (TT c x.length + 1) * (q + 2 + k * (g + 3)) ≤ 2 ^ i.length) :
    chkM k q g c δ P Q
      (x, rd k q g P Q ((List.range (2 ^ i.length)).map (cell k q g w st wr x.length)) x i ++ i) = true := by
  obtain ⟨h0, hT, hstep⟩ := hrun
  set n := x.length with hn
  set B := q + 2 + k * (g + 3) with hB
  set tab := (List.range (2 ^ i.length)).map (cell k q g w st wr n) with htab
  set t := TMC.Pad.nu i with ht
  have hRc : ∀ l < aR k q g, addr k q g P Q l n t < 2 ^ i.length →
      (rd k q g P Q tab x i ++ i).getD l false = cell k q g w st wr n (addr k q g P Q l n t) := by
    intro l hl ha; rw [rd_in k q g P Q tab x i l hl ha, htab, tab_getD _ _ _ _ _ _ _ _ _ ha]
  have hrange : ∀ s ≤ TT c n, ∀ o < B, 2 ^ n + s * B + o < 2 ^ i.length := by
    intro s hs o ho
    have h1 : (s + 1) * B ≤ (TT c n + 1) * B := Nat.mul_le_mul_right _ (by omega)
    have h2 : s * B + o < (s + 1) * B := by rw [add_mul]; omega
    omega
  have haR : aR k q g = 2 * (q + 2) + 2 * (k * (g + 3)) + 1 := rfl
  set R := fun l => (rd k q g P Q tab x i ++ i).getD l false with hR
  have hstAt : ∀ s ≤ TT c n, ∀ off, (∀ o < q + 2, addr k q g P Q (off + o) n t = 2 ^ n + s * B + o) →
      off + (q + 2) ≤ aR k q g → stD q R off = st s := by
    intro s hs off hoff hle
    apply stD_eq
    intro o ho
    have ha := hoff o ho
    simp only [hR]
    rw [hRc _ (by omega) (by rw [ha]; exact hrange s hs o (by omega)), ha, cell_st k q g w st wr n s o ho]
  unfold chkM
  simp only [rd_drop]
  rw [← ht, ← hR, ← hn]
  by_cases hgt : TT c n < t
  · simp [core, hgt]
  have hst0 : stD q R 0 = st t :=
    hstAt t (by omega) 0 (fun o ho => by rw [zero_add, addr_st k q g P Q n t o ho]) (by omega)
  by_cases heq : t = TT c n
  · have h1 : stD q R 0 = 1 := by rw [hst0, heq, hT]
    simp [core, hgt, heq, h1]
  have hlt : t < TT c n := by omega
  have hst1 : stD q R (q + 2) = st (t + 1) :=
    hstAt (t + 1) (by omega) (q + 2) (fun o ho => by rw [addr_st1 k q g P Q n t o ho]) (by omega)
  have hwrAt : ∀ (s : ℕ), s ≤ TT c n → ∀ (j : Fin k) (off : ℕ),
      (∀ o < g + 3, addr k q g P Q (off + o) n t = 2 ^ n + s * B + (q + 2 + (j.val * (g + 3) + o))) →
      off + (g + 3) ≤ aR k q g → wrD g R off = wr j s := by
    intro s hs j off hoff hle
    apply wrD_eq
    intro o ho
    have ha := hoff o ho
    have hj := jlt j o ho
    simp only [hR]
    rw [hRc _ (by omega) (by rw [ha]; exact hrange s hs _ (by omega)), ha, cell_wr k q g w st wr n s j o ho]
  have hwr : ∀ j : Fin k, wrD g R (2 * (q + 2) + j.val * (g + 3)) = wr j t := by
    intro j
    have := jlt (g := g) j (g + 2) (by omega)
    refine hwrAt t (by omega) j _ (fun o ho => ?_) (by omega)
    rw [Nat.add_assoc, addr_wr k q g P Q n t j o ho]
  have hsym : symOf k q g R (fun j => decide (Q (j, n, t) = 0)) (decide (P (0, n, t) < n))
      (decide (P (0, n, t) < n + 2 ^ n)) (x.getD (P (0, n, t)) false) = symS k g P Q x w wr t := by
    funext j
    unfold symOf symS
    rw [← hn]
    by_cases hq : Q (j.val, n, t) = 0
    · simp only [hq, decide_true, if_true, ← hn]
      by_cases hj0 : j.val = 0
      · simp only [hj0, true_and, decide_eq_true_eq]
        by_cases hp : P (0, n, t) < n + 2 ^ n
        · simp only [hp, if_true]
          by_cases hpn : P (0, n, t) < n
          · rw [List.getD_append _ _ _ _ hpn]; simp [hpn]
          · have hw1 : P (0, n, t) - n < 2 ^ n := by omega
            have hR1 : R (aR k q g - 1) = w.getD (P (0, n, t) - n) false := by
              simp only [hR]
              rw [hRc _ (by omega) (by rw [addr_w]; exact lt_of_lt_of_le hw1 (by omega)), addr_w,
                cell_w k q g w st wr n _ hw1]
            rw [List.getD_append_right _ _ _ _ (by omega)]
            simp [hpn, hR1, ← hn]
        · simp [hp]
      · simp [hj0]
    · simp only [hq, decide_false, Bool.false_eq_true, if_false]
      have := jlt (g := g) j (g + 2) (by omega)
      have hQt := hQ j.val t
      refine hwrAt (Q (j.val, n, t) - 1) (by have := hQ j.val t; omega) j (2 * (q + 2) + k * (g + 3) + j.val * (g + 3)) (fun o ho => ?_) (by simp only [haR]; omega)
      rw [Nat.add_assoc, addr_wq k q g P Q n t j o ho]
  obtain ⟨e1, e2⟩ := hstep t hlt
  simp only [core, hgt, heq, decide_false, if_false, hst0, hst1, hwr, hsym]
  simp only [Bool.false_eq_true, if_false, decide_eq_true_eq]
  exact ⟨fun hz => by rw [hz, h0], e1, e2⟩

theorem TT_pos (n : ℕ) : 0 < TT c n := by
  simp only [TT]; have := Nat.one_le_two_pow (n := n); have := Nat.one_le_pow c (n + 1) (by omega); nlinarith

/-- **(←)**: a tableau accepted at every index decodes to an accepting run. -/
theorem bwd (x tab : List Bool) (N : ℕ) (htab : tab.length = 2 ^ N)
    (hN : 2 ^ x.length + (TT c x.length + 1) * (q + 2 + k * (g + 3)) ≤ 2 ^ N)
    (hQ : ∀ (j : ℕ) t, Q (j, x.length, t) ≤ t)
    (hchk : ∀ i : List Bool, i.length = N → chkM k q g c δ P Q (x, rd k q g P Q tab x i ++ i) = true) :
    ∃ w : List Bool, w.length = 2 ^ x.length ∧ ∃ st wr, RunP k q g c δ P Q x w st wr := by
  set n := x.length with hn
  set B := q + 2 + k * (g + 3) with hB
  have haR : aR k q g = 2 * (q + 2) + 2 * (k * (g + 3)) + 1 := rfl
  set Rt : ℕ → Bool := fun m => tab.getD m false with hRt
  set w := tab.take (2 ^ n) with hw
  have h2n : 2 ^ n ≤ 2 ^ N := by
    have : 0 ≤ (TT c n + 1) * B := Nat.zero_le _
    omega
  have hwl : w.length = 2 ^ n := by simp [hw, htab, h2n]
  set st : ℕ → Fin (q + 2) := fun s => stD q Rt (2 ^ n + s * B) with hst
  set wr : Fin k → ℕ → Fin (g + 3) := fun j s => wrD g Rt (2 ^ n + s * B + (q + 2 + j.val * (g + 3))) with hwr
  have hrange : ∀ s ≤ TT c n, ∀ o < B, 2 ^ n + s * B + o < 2 ^ N := by
    intro s hs o ho
    have h1 : (s + 1) * B ≤ (TT c n + 1) * B := Nat.mul_le_mul_right _ (by omega)
    have h2 : s * B + o < (s + 1) * B := by rw [add_mul]; omega
    omega
  -- the check at step s
  have key : ∀ s ≤ TT c n, chkM k q g c δ P Q
      (x, rd k q g P Q tab x (TMC.Pad.padTo (List.replicate N false) (Nat.bits s)) ++
        TMC.Pad.padTo (List.replicate N false) (Nat.bits s)) = true := fun s _ =>
    hchk _ (by rw [TMC.Pad.length_padTo]; simp)
  have hnu : ∀ s ≤ TT c n, TMC.Pad.nu (TMC.Pad.padTo (List.replicate N false) (Nat.bits s)) = s := by
    intro s hs
    apply nu_idx
    simp only [List.length_replicate]
    have := hrange s hs 0 (by omega)
    have : s ≤ s * B := Nat.le_mul_of_pos_right s (by omega)
    have := Nat.one_le_two_pow (n := n)
    omega
  refine ⟨w, hwl, st, wr, ?_⟩
  -- decoding lemmas at step s
  have dec : ∀ s ≤ TT c n,
      let i := TMC.Pad.padTo (List.replicate N false) (Nat.bits s)
      let R := fun l => (rd k q g P Q tab x i ++ i).getD l false
      (∀ l < aR k q g, addr k q g P Q l n s < 2 ^ N → R l = Rt (addr k q g P Q l n s)) := by
    intro s hs i R l hl ha
    have hi : i.length = N := by simp [i, TMC.Pad.length_padTo]
    simp only [R]
    rw [rd_in k q g P Q tab x i l hl (by rw [hi, hnu s hs]; exact ha), hnu s hs]
  have step : ∀ s ≤ TT c n, (s = TT c n → st s = 1) ∧ (s < TT c n → (s = 0 → st s = 0) ∧
      st (s + 1) = (δ (st s) (symS k g P Q x w wr s)).1 ∧ ∀ j, wr j s = (δ (st s) (symS k g P Q x w wr s)).2 j) := by
    intro s hs
    have hk := key s hs
    have hR := dec s hs
    set i := TMC.Pad.padTo (List.replicate N false) (Nat.bits s) with hi
    set R := fun l => (rd k q g P Q tab x i ++ i).getD l false with hRdef
    have hR : ∀ l < aR k q g, addr k q g P Q l n s < 2 ^ N → R l = Rt (addr k q g P Q l n s) := hR
    unfold chkM at hk
    simp only [rd_drop] at hk
    rw [hnu s hs, ← hRdef, ← hn] at hk
    have hgt : ¬ TT c n < s := by omega
    have hst0 : stD q R 0 = st s := by
      refine stD_congr _ _ _ _ _ (fun o ho => ?_)
      rw [zero_add, hR o (by omega) (by rw [addr_st k q g P Q n s o ho]; exact hrange s hs o (by omega)),
        addr_st k q g P Q n s o ho]
    constructor
    · intro heq
      simp only [core, hgt, heq, decide_false, decide_true, Bool.false_eq_true, if_false, if_true,
        decide_eq_true_eq] at hk
      rw [← hst0]; simpa using hk
    intro hlt
    have hne : s ≠ TT c n := by omega
    have hst1 : stD q R (q + 2) = st (s + 1) := by
      refine stD_congr _ _ _ _ _ (fun o ho => ?_)
      rw [hR _ (by omega) (by rw [addr_st1 k q g P Q n s o ho]; exact hrange (s + 1) (by omega) o (by omega)),
        addr_st1 k q g P Q n s o ho]
    have hwrj : ∀ j : Fin k, wrD g R (2 * (q + 2) + j.val * (g + 3)) = wr j s := by
      intro j
      have := jlt (g := g) j (g + 2) (by omega)
      refine wrD_congr _ _ _ _ _ (fun o ho => ?_)
      have hj := jlt (g := g) j o ho
      rw [Nat.add_assoc, hR _ (by omega) (by rw [addr_wr k q g P Q n s j o ho]; exact hrange s hs _ (by omega)),
        addr_wr k q g P Q n s j o ho]
      congr 1; ring
    have hsym : symOf k q g R (fun j => decide (Q (j, n, s) = 0)) (decide (P (0, n, s) < n))
        (decide (P (0, n, s) < n + 2 ^ n)) (x.getD (P (0, n, s)) false) = symS k g P Q x w wr s := by
      funext j
      unfold symOf symS
      rw [← hn]
      by_cases hq : Q (j.val, n, s) = 0
      · simp only [hq, decide_true, if_true]
        by_cases hj0 : j.val = 0
        · simp only [hj0, true_and, decide_eq_true_eq]
          by_cases hp : P (0, n, s) < n + 2 ^ n
          · simp only [hp, if_true]
            by_cases hpn : P (0, n, s) < n
            · rw [List.getD_append _ _ _ _ hpn]; simp [hpn]
            · have hw1 : P (0, n, s) - n < 2 ^ n := by omega
              have hR1 : R (aR k q g - 1) = w.getD (P (0, n, s) - n) false := by
                rw [hR _ (by omega) (by rw [addr_w]; exact lt_of_lt_of_le hw1 h2n), addr_w]
                simp only [hRt, hw, List.getD_eq_getElem?_getD, List.getElem?_take, hw1, if_true]
              rw [List.getD_append_right _ _ _ _ (by omega)]
              simp [hpn, hR1, ← hn]
          · simp [hp]
        · simp [hj0]
      · simp only [hq, decide_false, Bool.false_eq_true, if_false]
        have := jlt (g := g) j (g + 2) (by omega)
        have hQt := hQ j.val s
        refine wrD_congr _ _ _ _ _ (fun o ho => ?_)
        have hj := jlt (g := g) j o ho
        rw [Nat.add_assoc, hR _ (by omega) (by
            rw [addr_wq k q g P Q n s j o ho]; exact hrange (Q (j.val, n, s) - 1) (by omega) _ (by omega)),
          addr_wq k q g P Q n s j o ho]
        congr 1; ring
    simp only [core, hgt, hne, decide_false, Bool.false_eq_true, if_false, decide_eq_true_eq,
      hst0, hst1, hwrj, hsym] at hk
    obtain ⟨hz, e1, e2⟩ := hk
    exact ⟨fun h0 => hz (by simp [h0]), e1, e2⟩
  refine ⟨?_, ?_, fun t ht => (step t ht.le).2 ht |>.2⟩
  · have hT := TT_pos c n
    exact ((step 0 (by omega)).2 hT).1 rfl
  · exact (step (TT c n) le_rfl).1 rfl

end main

end TMC.Succ
end


-- ==== PEqualNP.TMC.SuccM
section

/-! # Succinct tableau: the machines -/

namespace TMC.SuccM
open TMC.Pipeline TMC.Atoms TMC.NumKit TMC.Succ TMC.Pad PEqualNP.Library PEqualNP.CircuitLowerBounds

variable {P Q : ℕ × ℕ × ℕ → ℕ}

theorem nE : ComputableInPolyTime EB encodeNat (fun p : List Bool × List Bool => p.1.length) := TMC.Poly.lenB
theorem tE : ComputableInPolyTime EB encodeNat (fun p : List Bool × List Bool => nu p.2) := TMC.Poly.nuB
theorem wE : ComputableInPolyTime EB encodeNat (fun p : List Bool × List Bool => 2 ^ p.1.length) :=
  pow2B_polyTime
theorem cE (m : ℕ) : ComputableInPolyTime EB encodeNat (fun _ : List Bool × List Bool => m) := constN nE m

/-- address machine for read `l`. -/
theorem addrE (k q g : ℕ) (hP : ComputableInPolyTime TMC.Bridge.EU Nat.bits P)
    (hQ : ComputableInPolyTime TMC.Bridge.EU Nat.bits Q) (l : ℕ) :
    ComputableInPolyTime EB encodeNat (fun p : List Bool × List Bool => addr k q g P Q l p.1.length (nu p.2)) := by
  set B := q + 2 + k * (g + 3)
  by_cases h1 : l < q + 2
  · have h := addN (addN wE (mulN tE (cE B))) (cE l)
    convert h using 2 with p; simp [addr, h1, B]
  by_cases h2 : l < 2 * (q + 2)
  · have h := addN (addN wE (mulN (addN tE (cE 1)) (cE B))) (cE (l - (q + 2)))
    convert h using 2 with p; simp only [addr, h1, h2, if_false, if_true, B]
  by_cases h3 : l < 2 * (q + 2) + k * (g + 3)
  · have h := addN (addN wE (mulN tE (cE B))) (cE (q + 2 + (l - 2 * (q + 2))))
    convert h using 2 with p; simp only [addr, h1, h2, h3, if_false, if_true, B]
  by_cases h4 : l < 2 * (q + 2) + 2 * (k * (g + 3))
  · have h := addN (addN wE (mulN (subN (headN hQ ((l - 2 * (q + 2) - k * (g + 3)) / (g + 3))) (cE 1)) (cE B)))
      (cE (q + 2 + (l - 2 * (q + 2) - k * (g + 3))))
    convert h using 2 with p; simp only [addr, h1, h2, h3, h4, if_false, if_true, B]
  · have h := subN (headN hP 0) nE
    convert h using 2 with p; simp only [addr, h1, h2, h3, h4, if_false]

/-- `idx l`. -/
theorem idxE (k q g : ℕ) (hP : ComputableInPolyTime TMC.Bridge.EU Nat.bits P)
    (hQ : ComputableInPolyTime TMC.Bridge.EU Nat.bits Q) (l : ℕ) :
    ComputableInPolyTime encodePair (fun y : List Bool => y)
      (fun p : List Bool × List Bool => padTo p.2 (Nat.bits (addr k q g P Q l p.1.length (nu p.2)))) :=
  idxOf (addrE k q g hP hQ l)

theorem core_congr (k q g : ℕ) (δ : Fin (q + 2) → (Fin k → Fin (g + 3)) → Fin (q + 2) × (Fin k → Fin (g + 3)))
    (R R' : ℕ → Bool) (gt eqT z0 : Bool) (qz qz' : ℕ → Bool) (pltn plt inb : Bool)
    (hR : ∀ m < aR k q g, R m = R' m) (hq : ∀ j < k, qz j = qz' j) :
    core k q g δ R gt eqT z0 qz pltn plt inb = core k q g δ R' gt eqT z0 qz' pltn plt inb := by
  have haR : aR k q g = 2 * (q + 2) + 2 * (k * (g + 3)) + 1 := rfl
  have e0 : stD q R 0 = stD q R' 0 := stD_congr _ _ _ _ _ (fun o ho => hR _ (by omega))
  have e1 : stD q R (q + 2) = stD q R' (q + 2) := stD_congr _ _ _ _ _ (fun o ho => hR _ (by omega))
  have ew : ∀ j : Fin k, wrD g R (2 * (q + 2) + j.val * (g + 3)) = wrD g R' (2 * (q + 2) + j.val * (g + 3)) := by
    intro j; refine wrD_congr _ _ _ _ _ (fun o ho => hR _ ?_)
    have := jlt (g := g) j o ho; omega
  have es : symOf k q g R qz pltn plt inb = symOf k q g R' qz' pltn plt inb := by
    funext j
    have hw : wrD g R (2 * (q + 2) + k * (g + 3) + j.val * (g + 3)) =
        wrD g R' (2 * (q + 2) + k * (g + 3) + j.val * (g + 3)) := by
      refine wrD_congr _ _ _ _ _ (fun o ho => hR _ ?_)
      have := jlt (g := g) j o ho; omega
    simp only [symOf, hq j.val j.isLt, hR (aR k q g - 1) (by omega), hw]
  simp only [core, e0, e1, ew, es]

theorem getD_padTo (I A : List Bool) (l : ℕ) (hl : l < I.length) :
    (padTo I A).getD l false = A.getD l false := by
  simp only [padTo]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hl]
  by_cases h : l < A.length
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_append_right (by omega), List.getElem?_replicate,
      List.getElem?_eq_none (show A.length ≤ l by omega)]
    split <;> rfl

/-- read bit `l` of the second component. -/
theorem readE (l : ℕ) : ComputableInPolyTime EB Computability.encodeBool
    (fun p : List Bool × List Bool => p.2.getD l false) := by
  have h := comp sndB (TMC.Table.tableB_polyTime (l + 1) (fun z => z.getD l false))
  refine retype _ _ _ id (fun _ => rfl) (fun p => ?_) h
  simp only [id]
  rw [getD_padTo _ _ _ (by simp)]

/-- the first component. -/
theorem fstE : ComputableInPolyTime encodePair (fun y : List Bool => y) (fun p : List Bool × List Bool => p.1) := by
  have h := comp (TMC.Fan.swapT (fun y : List Bool => y) (fun y : List Bool => y)) (comp toEB sndB)
  exact h

/-- the finite Boolean part of `chk`, read off the bit vector. -/
def Gc (k q g : ℕ) (δ : Fin (q + 2) → (Fin k → Fin (g + 3)) → Fin (q + 2) × (Fin k → Fin (g + 3)))
    (l : List Bool) : Bool :=
  core k q g δ (fun m => (l.drop 1).getD m false) (l.getD 0 false)
    (((l.drop 1).drop (aR k q g)).getD 0 false) (((l.drop 1).drop (aR k q g)).getD 1 false)
    (fun j => (((l.drop 1).drop (aR k q g)).drop 2).getD j false)
    ((((l.drop 1).drop (aR k q g)).drop (2 + k)).getD 0 false)
    ((((l.drop 1).drop (aR k q g)).drop (2 + k)).getD 1 false)
    ((((l.drop 1).drop (aR k q g)).drop (2 + k)).getD 2 false)

theorem chkE (k q g c : ℕ) (δ : Fin (q + 2) → (Fin k → Fin (g + 3)) → Fin (q + 2) × (Fin k → Fin (g + 3)))
    (hP : ComputableInPolyTime TMC.Bridge.EU Nat.bits P)
    (hQ : ComputableInPolyTime TMC.Bridge.EU Nat.bits Q) :
    ComputableInPolyTime EB Computability.encodeBool (chkM k q g c δ P Q) := by
  set a := aR k q g with ha
  have pre : ComputableInPolyTime EB EB (fun p : List Bool × List Bool => (p.1, p.2.drop a)) :=
    TMC.Split.dropB a
  have TTE := TMC.Poly.stepsB c
  have gtE : ComputableInPolyTime EB Computability.encodeBool
      (fun p : List Bool × List Bool => decide (TT c p.1.length < nu (p.2.drop a))) := by
    have h := comp pre (ltN TTE tE); exact h
  have eqE : ComputableInPolyTime EB Computability.encodeBool
      (fun p : List Bool × List Bool => decide (nu (p.2.drop a) = TT c p.1.length)) := by
    have h := comp pre (eqN tE TTE); exact h
  have z0E : ComputableInPolyTime EB Computability.encodeBool
      (fun p : List Bool × List Bool => decide (nu (p.2.drop a) = 0)) := by
    have h := comp pre (eqN tE (cE 0)); exact h
  have qzE : ∀ j : ℕ, ComputableInPolyTime EB Computability.encodeBool
      (fun p : List Bool × List Bool => decide (Q (j, p.1.length, nu (p.2.drop a)) = 0)) := fun j => by
    have h := comp pre (eqN (headN hQ j) (cE 0)); exact h
  have pnE : ComputableInPolyTime EB Computability.encodeBool
      (fun p : List Bool × List Bool => decide (P (0, p.1.length, nu (p.2.drop a)) < p.1.length)) := by
    have h := comp pre (ltN (headN hP 0) nE); exact h
  have plE : ComputableInPolyTime EB Computability.encodeBool
      (fun p : List Bool × List Bool => decide (P (0, p.1.length, nu (p.2.drop a)) < p.1.length + 2 ^ p.1.length)) := by
    have h := comp pre (ltN (headN hP 0) (addN nE wE)); exact h
  have inE : ComputableInPolyTime EB Computability.encodeBool
      (fun p : List Bool × List Bool => p.1.getD (P (0, p.1.length, nu (p.2.drop a))) false) := by
    have hb : ComputableInPolyTime EB Nat.bits
        (fun p : List Bool × List Bool => P (0, p.1.length, nu (p.2.drop a))) := by
      have h := comp pre (comp (headN hP 0) TMC.Bridge.bitsOut_polyTime); exact h
    have hf := fanC TMC.Fst.fstB hb
    have hf' := retype EB (fun q : List Bool × ℕ => pairs q.1 ++ false :: Nat.bits q.2)
      (fun p : List Bool × List Bool => (p.1, P (0, p.1.length, nu (p.2.drop a)))) id (fun _ => rfl)
      (fun _ => by simp) hf
    have h := comp hf' TMC.Lookup.lookup_polyTime
    exact h
  set rds : List (List Bool × List Bool → Bool) := (List.range a).map (fun l => fun p => p.2.getD l false)
  set qzs : List (List Bool × List Bool → Bool) :=
    (List.range k).map (fun j => fun p => decide (Q (j, p.1.length, nu (p.2.drop a)) = 0))
  set fs := rds ++ ([fun p => decide (nu (p.2.drop a) = TT c p.1.length), fun p => decide (nu (p.2.drop a) = 0)] ++
    (qzs ++ [fun p => decide (P (0, p.1.length, nu (p.2.drop a)) < p.1.length),
      fun p => decide (P (0, p.1.length, nu (p.2.drop a)) < p.1.length + 2 ^ p.1.length),
      fun p => p.1.getD (P (0, p.1.length, nu (p.2.drop a))) false])) with hfs
  have hs : ∀ f ∈ fs, ComputableInPolyTime EB Computability.encodeBool f := by
    intro f hf
    simp only [hfs, rds, qzs, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hf
    rcases hf with ⟨l, -, rfl⟩ | (rfl | rfl) | ⟨j, -, rfl⟩ | rfl | rfl | rfl
    · exact readE l
    · exact eqE
    · exact z0E
    · exact qzE j
    · exact pnE
    · exact plE
    · exact inE
  have h := TMC.BoolKit.boolOf _ fs gtE hs (Gc k q g δ)
  refine retype _ _ _ id (fun _ => rfl) (fun p => ?_) h
  simp only [id]
  congr 1
  set Av := (List.range a).map (fun l => p.2.getD l false) with hAv
  set Cv := (List.range k).map (fun j => decide (Q (j, p.1.length, nu (p.2.drop a)) = 0)) with hCv
  set Dv := [decide (P (0, p.1.length, nu (p.2.drop a)) < p.1.length),
    decide (P (0, p.1.length, nu (p.2.drop a)) < p.1.length + 2 ^ p.1.length),
    p.1.getD (P (0, p.1.length, nu (p.2.drop a))) false] with hDv
  have hlist : ((fun p : List Bool × List Bool => decide (TT c p.1.length < nu (p.2.drop a))) :: fs).map (· p) =
      decide (TT c p.1.length < nu (p.2.drop a)) :: (Av ++ (decide (nu (p.2.drop a) = TT c p.1.length) ::
        decide (nu (p.2.drop a) = 0) :: (Cv ++ Dv))) := by
    simp [hfs, rds, qzs, hAv, hCv, hDv, List.map_append, Function.comp_def]
  rw [hlist]
  have hAl : Av.length = a := by simp [hAv]
  have hCl : Cv.length = k := by simp [hCv]
  simp only [Gc, List.drop_one, List.tail_cons, List.getD_cons_zero, ← ha]
  rw [List.drop_left' hAl]
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.drop_succ_cons, List.drop_zero]
  have hD : (decide (nu (p.2.drop a) = TT c p.1.length) :: decide (nu (p.2.drop a) = 0) :: (Cv ++ Dv)).drop (2 + k) = Dv := by
    rw [show 2 + k = k + 1 + 1 by omega]; simp only [List.drop_succ_cons]
    exact List.drop_left' hCl
  rw [hD]
  unfold chkM
  rw [← ha]
  apply core_congr
  · intro m hm
    rw [← ha] at hm
    rw [List.getD_append _ _ _ _ (by rw [hAl]; exact hm)]
    simp [hAv, List.getD_eq_getElem?_getD, List.getElem?_range hm]
  · intro j hj
    rw [List.getD_append _ _ _ _ (by rw [hCl]; exact hj)]
    simp [hCv, List.getD_eq_getElem?_getD, List.getElem?_range hj]

end TMC.SuccM

#print axioms TMC.SuccM.idxE
end


-- ==== PEqualNP.TMC.SuccMain
section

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
end


-- ==== PEqualNP.Library.Machines.ComposeTime
section

/-!
# Composition with general time bounds

Helper module (proofs only, no statement may use it). The composite machine `comp M1 M2 φ d`
runs the first machine, moves its output across, then runs the second machine. Here the run
length is packaged with arbitrary time functions instead of polynomials: the first function runs
in time `t₁`, its encoded output has length at most `len n`, and the second runs in a monotone
time `t₂`.
-/

namespace PEqualNP.Library.Machines

open Turing

/-- Composition with general time bounds: the first function runs in time `t₁`, its encoded
output has length at most `len n` on inputs of encoded length `n`, the second runs in a monotone
time `t₂`. -/
theorem comp_time {α β γ αΓ βΓ γΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (ec : γ → List γΓ) (f : α → β) (g : β → γ) (t₁ t₂ len : ℕ → ℕ)
    (h₁ : PEqualNP.Library.ComputableInTime ea eb f t₁)
    (h₂ : PEqualNP.Library.ComputableInTime eb ec g t₂)
    (hmono : Monotone t₂)
    (hlen : ∀ a, (eb (f a)).length ≤ len (ea a).length) :
    PEqualNP.Library.ComputableInTime ea ec (fun a => g (f a))
      (fun n => t₁ n + (2 * len n + 2) + t₂ (len n)) := by
  classical
  obtain ⟨c1, hc1⟩ := h₁
  obtain ⟨c2, hc2⟩ := h₂
  let φ : c1.tm.Γ c1.tm.k₁ → c2.tm.Γ c2.tm.k₀ :=
    fun x => c2.inputAlphabet.invFun (c1.outputAlphabet x)
  let d : Option (c2.tm.Γ c2.tm.k₀) :=
    if h : Nonempty (c2.tm.Γ c2.tm.k₀) then some (Classical.choice h) else none
  have hd : d = none → IsEmpty (c2.tm.Γ c2.tm.k₀) := by
    intro h
    by_cases hn : Nonempty (c2.tm.Γ c2.tm.k₀)
    · simp [d, hn] at h
    · exact not_nonempty_iff.mp hn
  let T : ℕ → ℕ := fun n => t₁ n + (2 * len n + 2) + t₂ (len n)
  have key : ∀ a, ∃ n, n ≤ T (ea a).length ∧
      (flip bind (TM2.step (prog c1.tm c2.tm φ d)))^[n]
          (some (initList (comp c1.tm c2.tm φ d) (List.map c1.inputAlphabet.invFun (ea a)))) =
        some (haltList (comp c1.tm c2.tm φ d)
          (List.map c2.outputAlphabet.invFun (ec (g (f a))))) := by
    intro a
    have r1 := c1.outputsFun a
    have r2 := c2.outputsFun (f a)
    have hφ : (List.map c1.outputAlphabet.invFun (eb (f a))).map φ =
        List.map c2.inputAlphabet.invFun (eb (f a)) := by
      rw [List.map_map]
      refine List.map_congr_left fun y _ => ?_
      show c2.inputAlphabet.invFun (c1.outputAlphabet (c1.outputAlphabet.invFun y)) = _
      exact congrArg _ (c1.outputAlphabet.right_inv y)
    have h2 : (flip bind (TM2.step c2.tm.m))^[r2.steps]
        (some (initList c2.tm ((List.map c1.outputAlphabet.invFun (eb (f a))).map φ))) =
        some (haltList c2.tm (List.map c2.outputAlphabet.invFun (ec (g (f a))))) := by
      rw [hφ]; exact r2.evals_in_steps
    obtain ⟨n, hn, -, hrun⟩ := comp_run φ d hd _ _ _ r1.steps r2.steps r1.evals_in_steps h2
    refine ⟨n, hn.trans ?_, hrun⟩
    have b1 : r1.steps ≤ t₁ (ea a).length := r1.steps_le_m.trans (hc1 _)
    have b2 : r2.steps ≤ t₂ (len (ea a).length) :=
      (r2.steps_le_m.trans (hc2 _)).trans (hmono (hlen a))
    have b3 := hlen a
    simp only [T, List.length_map]
    omega
  exact ⟨{
    tm := comp c1.tm c2.tm φ d
    inputAlphabet := c1.inputAlphabet
    outputAlphabet := c2.outputAlphabet
    time := T
    outputsFun := fun a =>
      ⟨⟨Classical.choose (key a), (Classical.choose_spec (key a)).2⟩,
        (Classical.choose_spec (key a)).1⟩ }, fun _ => le_rfl⟩

/-- A polynomial-time function is computable within its polynomial, as a time function. -/
theorem time_of_polyTime {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (h : PEqualNP.Library.ComputableInPolyTime ea eb f) :
    ∃ p : Polynomial ℕ, PEqualNP.Library.ComputableInTime ea eb f (fun n => p.eval n) := by
  obtain ⟨c⟩ := h
  exact ⟨c.time, ⟨{
    tm := c.tm
    inputAlphabet := c.inputAlphabet
    outputAlphabet := c.outputAlphabet
    time := fun n => c.time.eval n
    outputsFun := c.outputsFun }, fun _ => le_rfl⟩⟩

/-- The time bound can be weakened. -/
theorem time_mono {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    {t t' : ℕ → ℕ} (h : PEqualNP.Library.ComputableInTime ea eb f t) (ht : ∀ n, t n ≤ t' n) :
    PEqualNP.Library.ComputableInTime ea eb f t' := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun n => (hc n).trans (ht n)⟩

end PEqualNP.Library.Machines
end


-- ==== PEqualNP.Defs.TimeAlt
section

/-!
# Time classes up to constants, alternation in verifier form, and the fixed-pair link

Definitions for the conditional steps of the evasion chain. Read by the red team as drafts
(`reviews/attack-defs-2026-11-22.md`, last section) before they were placed here.

* `DTIMEO t`: deterministic time `K * t + K` for some `K` (no linear speedup is proved for the
  machine model, so classes are read up to constants).
* `NLIN a`: nondeterministic linear time in verifier form; the witness bound `a * |x|` is carried
  inside the relation.
* `Alt j s P`: `j` alternating blocks of length exactly `s`, the leading block existential.
  `Alt 0` is degenerate: use `j ≥ 1`.
* `SigmaV j T`: `j` alternations of blocks of length exactly `T |x|`, then a linear-time check.
* `Constructible T`: monotone, at least the identity, unary pad writable in time `c * T + c`.
* `HLint c`, `FP3 p q`: the hard link in integer-exponent form and its fixed-pair form at three
  alternations. These are HYPOTHESES of conditional statements; neither is proved.
* `rootUp v x`: the ceiling of the `v`-th root of `x`; `Coll u v`: nondeterministic linear time
  inside deterministic time of order `n^(u/v)`.
-/

namespace PEqualNP.Library

/-- D1. DTIME up to a constant factor and an additive constant. -/
def DTIMEO (t : ℕ → ℕ) : Set (Language Bool) :=
  {L | ∃ K : ℕ, L ∈ DTIME (fun n => K * t n + K)}

/-- D2. Nondeterministic linear time in verifier form. The witness length bound `a * |x|` is
carried inside the relation (fix F7 of the route's note 210). -/
def NLIN (a : ℕ) : Set (Language Bool) :=
  {L | ∃ (R : Set (List Bool × List Bool)) (K : ℕ),
    DecidableInTime encodePair R (fun l => K * l + K) ∧
      (∀ x w : List Bool, (x, w) ∈ R → w.length ≤ a * x.length) ∧
      ∀ x : List Bool, x ∈ L ↔ ∃ w : List Bool, (x, w) ∈ R}

/-- D3. `i` alternating blocks of length exactly `s`, the leading block existential. -/
def Alt : ℕ → ℕ → (List Bool → Prop) → Prop
  | 0, _, P => P []
  | i + 1, s, P => ∃ y : List Bool, y.length = s ∧ ¬ Alt i s (fun w => ¬ P (y ++ w))

/-- D4. Sigma_j time O(T) in verifier form: `j` blocks of length exactly `T |x|`, then a
linear-time check of the pair (input, all blocks). -/
def SigmaV (j : ℕ) (T : ℕ → ℕ) : Set (Language Bool) :=
  {L | ∃ (R : Set (List Bool × List Bool)) (K : ℕ),
    DecidableInTime encodePair R (fun l => K * l + K) ∧
      ∀ x : List Bool, x ∈ L ↔ Alt j (T x.length) (fun w => (x, w) ∈ R)}

/-- D5. Time-constructible, monotone, at least linear. -/
def Constructible (T : ℕ → ℕ) : Prop :=
  Monotone T ∧ (∀ n, n ≤ T n) ∧ ∃ c : ℕ,
    ComputableInTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun x : List Bool => List.replicate (T x.length) true) (fun n => c * T n + c)

/-- The hard link in integer-exponent form, for one collapse exponent `c`. -/
def HLint (c : ℕ) : Prop :=
  ∃ j p q : ℕ, 1 ≤ j ∧ 1 ≤ p ∧ c ^ j * p < q ∧
    ∀ L ∈ DTIMEO (fun m => 2 ^ (q * m)),
      ∃ K : ℕ, 1 ≤ K ∧ L ∈ SigmaV j (fun m => K * 2 ^ (p * m) + K)

/-- The fixed-pair link at three alternations, all languages: deterministic time `2^(q m)` up to
constants is inside three-alternation time `O(2^(p m))`. -/
def FP3 (p q : ℕ) : Prop :=
  ∀ L ∈ DTIMEO (fun m => 2 ^ (q * m)),
    ∃ K : ℕ, 1 ≤ K ∧ L ∈ SigmaV 3 (fun m => K * 2 ^ (p * m) + K)

/-- The least `r` with `x ≤ r ^ v`: the ceiling of the `v`-th root of `x` (for `v ≥ 1`). -/
noncomputable def rootUp (v x : ℕ) : ℕ := sInf {r : ℕ | x ≤ r ^ v}

/-- The collapse hypothesis at the rational exponent `u / v`: nondeterministic linear time inside
deterministic time `O(ceil (n^(u/v)))`. -/
def Coll (u v : ℕ) : Prop :=
  ∀ a : ℕ, NLIN a ⊆ DTIMEO (fun n => rootUp v (n ^ u))

end PEqualNP.Library
end


-- ==== PEqualNP.Library.Evasion.Plan
section

/-!
# Evasion chain, conditional steps: draft definitions and the statements of the pieces

The definitions are in `PEqualNP/Defs/TimeAlt.lean` (read by the red team as drafts first).
Source: `routes/evasion/notes/156-builder-sketches.md` (definitions D1 to D5, steps C2, C3, C5
and the small tasks of its section 8) after `00-adversary-builder-sketches.md`.
Each piece is stated as a `Prop`; each is proved in its own file of this folder.
-/

namespace PEqualNP.Library

namespace Evasion

/-- An injective pairing into binary strings: the bits of the first string doubled, then
`false, true`, then the second string. -/
def enc2 (p : List Bool × List Bool) : List Bool :=
  (p.1.flatMap fun b => [b, b]) ++ [false, true] ++ p.2

/-- C2. -/
def StmtC2 : Prop :=
  P = NP → ∃ d : ℕ, ∀ a : ℕ, NLIN a ⊆ DTIMEO (fun n => n ^ d)

/-- C3. -/
def StmtC3 : Prop :=
  ∀ c : ℕ, (∀ a : ℕ, NLIN a ⊆ DTIMEO (fun n => n ^ c)) → 1 ≤ c →
    ∀ j : ℕ, 1 ≤ j → ∀ T : ℕ → ℕ, Constructible T →
      SigmaV j T ⊆ DTIMEO (fun n => T n ^ (c ^ j))

/-- C5: the chain's conclusion from the hard link. -/
def StmtC5 : Prop :=
  (∀ c : ℕ, 1 ≤ c → HLint c) → P ≠ NP

/-- T2u. -/
def StmtT2u : Prop :=
  ∀ V : List Bool × List Bool → Bool,
    ComputableInPolyTime encodePair Computability.encodeBool V →
      {z : List Bool | ∃ w : List Bool, w.length ≤ z.length ∧ V (z, w) = true} ∈ NP

/-- T2a. -/
def StmtT2a : Prop :=
  ∀ a b : ℕ, ∃ C : ℕ, ComputableInTime (fun x : List Bool => x) (fun x : List Bool => x)
    (fun x : List Bool => List.replicate (a * x.length + b) true) (fun n => C * n + C)

/-- T2b. -/
def StmtT2b : Prop :=
  ∀ (f : List Bool → List Bool) (C d : ℕ) (L L' : Language Bool),
    ComputableInTime (fun x : List Bool => x) (fun x : List Bool => x) f (fun n => C * n + C) →
    (∀ x, (f x).length ≤ C * x.length + C) → f ⁻¹' L' = L →
    L' ∈ DTIMEO (fun n => n ^ d) → 1 ≤ d → L ∈ DTIMEO (fun n => n ^ d)

/-- T3a. -/
def StmtT3a : Prop :=
  ∀ (L : Language Bool) (t : ℕ → ℕ), L ∈ DTIME t → Lᶜ ∈ DTIME (fun n => t n + 1)

/-- T3b. -/
def StmtT3b : Prop :=
  ∀ b e : ℕ, 1 ≤ e → Constructible (fun n => ((b + 1) * n + 1) ^ e)

/-- T3c. -/
def StmtT3c : Prop :=
  Function.Injective enc2 ∧ ∃ C : ℕ,
    ComputableInTime encodePair (fun x : List Bool => x) enc2 (fun l => C * l + C) ∧
      ∀ p : List Bool × List Bool, (enc2 p).length ≤ C * (p.1.length + p.2.length) + C

/-- T3d. -/
def StmtT3d : Prop :=
  (∀ (s : ℕ) (Q : List Bool → Prop), Alt 1 s Q ↔ ∃ y : List Bool, y.length = s ∧ Q y) ∧
  (∀ (s : ℕ) (Q : List Bool → Prop), Alt 2 s Q ↔
    ∃ y1 : List Bool, y1.length = s ∧ ∀ y2 : List Bool, y2.length = s → Q (y1 ++ y2)) ∧
  (∀ (i s : ℕ) (Q : List Bool → Prop), ¬ Alt (i + 1) s Q ↔
    ∀ y : List Bool, y.length = s → Alt i s (fun w => ¬ Q (y ++ w)))

/-- T5a. -/
def StmtT5a : Prop :=
  ∀ t t' : ℕ → ℕ, (∀ n, t n ≤ t' n) → DTIMEO t ⊆ DTIMEO t'

/-- T5b, the patch lemma. `C0` is fixed before the language. -/
def StmtT5b : Prop :=
  ∃ C0 : ℕ, ∀ (L : Language Bool) (s t : ℕ → ℕ) (K : ℕ),
    L ∈ DTIME (fun n => K * s n + K) →
    (∃ n0 : ℕ, ∀ n, n0 ≤ n → K * s n + K + 2 * n + C0 ≤ t n) →
    (∀ n, n + C0 ≤ t n) → L ∈ DTIME t

/-- T5c. -/
def StmtT5c : Prop :=
  ∀ r C0 : ℕ, 1 ≤ r → Constructible (fun m => 2 ^ (r * m) + m + C0)

/-- T5d. -/
def StmtT5d : Prop :=
  ∀ p' q : ℕ, p' < q → ∀ k : ℕ, ∃ i : ℕ, 2 * k * p' ^ i ≤ q ^ i

/-- T5e. -/
def StmtT5e : Prop :=
  ∀ p' q : ℕ, 1 ≤ p' → p' < q →
    (∀ s : ℕ, 1 ≤ s → DTIMEO (fun m => 2 ^ (q * s * m)) ⊆ DTIMEO (fun m => 2 ^ (p' * s * m))) →
    ∀ i r : ℕ, 1 ≤ r →
      DTIMEO (fun m => 2 ^ (q ^ i * r * m)) ⊆ DTIMEO (fun m => 2 ^ (p' ^ i * r * m))

/-- The target: the fixed-pair link refutes the collapse at every exponent `u / v` with
`(u / v)^3 < q / p`. -/
def StmtRung : Prop :=
  ∀ p q u v : ℕ, 1 ≤ p → 1 ≤ v → v ≤ u → p * u ^ 3 < q * v ^ 3 → FP3 p q → Coll u v → False

/-- No collapse of exponential time classes that holds at every scale (a padding form of the
time hierarchy, from the checked L-lib-088). -/
def StmtNoScaledCollapse : Prop :=
  ∀ P Q : ℕ, 1 ≤ P → P < Q →
    (∀ s : ℕ, 1 ≤ s → DTIMEO (fun m => 2 ^ (Q * s * m)) ⊆ DTIMEO (fun m => 2 ^ (P * s * m))) →
    False

/-- 3.1 of note 210. -/
def StmtDtimeoO : Prop :=
  ∀ (t t' : ℕ → ℕ) (A : ℕ), (∀ n, t n ≤ A * t' n + A) → DTIMEO t ⊆ DTIMEO t'

/-- 3.2 of note 210: the exponential clock with constants. -/
def StmtCLK : Prop :=
  ∀ p K : ℕ, 1 ≤ p → 1 ≤ K → Constructible (fun m => K * 2 ^ (p * m) + K)

end Evasion

end PEqualNP.Library
end


-- ==== PEqualNP.Library.Machines.Mul
section

/-!
# A machine that multiplies two lengths

Helper module (proofs only, no statement may use it).

Given a pair of strings `(x, w)` on its input stack, the machine writes `|x| * |w|` copies of
`true` on its output stack. It has five stacks: the input `I`, two counters `A` and `B`, a
temporary stack `C` and the output `O`.

* Label `split`: empty the input, one symbol on `A` for each symbol of `x`, one symbol on `B` for
  each symbol of `w`.
* Label `outer`: pop one symbol of `A`; when `A` is empty go to `clean`.
* Label `copy`: move `B` to `C`, writing one `true` on the output per symbol.
* Label `back`: move `C` back to `B`, then return to `outer`.
* Label `clean`: erase `B`, then halt.

It takes `|x| * (2 * |w| + 3) + |x| + 2 * |w| + 3` steps, which is at most
`2 * n ^ 2 + 5 * n + 3` for `n = |x| + |w|`.
-/

namespace PEqualNP.Library.Machines

open Turing

/-- The stacks of the multiplication machine. -/
inductive MulK
  | I | A | B | C | O
  deriving DecidableEq

instance : Fintype MulK :=
  Fintype.ofList [.I, .A, .B, .C, .O] (fun x => by cases x <;> simp)

/-- The labels of the multiplication machine. -/
inductive MulL
  | split | outer | copy | back | clean
  deriving DecidableEq

instance : Fintype MulL :=
  Fintype.ofList [.split, .outer, .copy, .back, .clean] (fun x => by cases x <;> simp)

/-- Stack alphabets: the input holds an encoded pair, every other stack holds bits. -/
@[reducible] def MulΓ : MulK → Type
  | .I => Bool ⊕ Bool
  | .A => Bool
  | .B => Bool
  | .C => Bool
  | .O => Bool

/-- The program. -/
def mulProg : MulL → TM2.Stmt MulΓ MulL (Option Bool)
  | .split =>
    .pop .I (fun _ o => o.map Sum.isLeft)
      (.branch (fun s => s.isSome)
        (.branch (fun s => s == some true)
          (.push .A (fun _ => true) (.goto fun _ => .split))
          (.push .B (fun _ => true) (.goto fun _ => .split)))
        (.goto fun _ => .outer))
  | .outer =>
    .pop .A (fun _ o => o)
      (.branch (fun s => s.isSome)
        (.goto fun _ => .copy)
        (.goto fun _ => .clean))
  | .copy =>
    .pop .B (fun _ o => o)
      (.branch (fun s => s.isSome)
        (.push .C (fun _ => true) (.push .O (fun _ => true) (.goto fun _ => .copy)))
        (.goto fun _ => .back))
  | .back =>
    .pop .C (fun _ o => o)
      (.branch (fun s => s.isSome)
        (.push .B (fun _ => true) (.goto fun _ => .back))
        (.goto fun _ => .outer))
  | .clean =>
    .pop .B (fun _ o => o)
      (.branch (fun s => s.isSome)
        (.goto fun _ => .clean)
        .halt)

/-- The machine. -/
def mulTM : FinTM2 where
  K := MulK
  k₀ := .I
  k₁ := .O
  Γ := MulΓ
  Λ := MulL
  main := .split
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ Bool))
  m := mulProg

/-- All five stacks. -/
def mstk (i : List (Bool ⊕ Bool)) (a b c o : List Bool) : ∀ k, List (MulΓ k)
  | .I => i
  | .A => a
  | .B => b
  | .C => c
  | .O => o

@[simp] theorem mstk_I (i : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    mstk i a b c o .I = i := rfl
@[simp] theorem mstk_A (i : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    mstk i a b c o .A = a := rfl
@[simp] theorem mstk_B (i : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    mstk i a b c o .B = b := rfl
@[simp] theorem mstk_C (i : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    mstk i a b c o .C = c := rfl
@[simp] theorem mstk_O (i : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    mstk i a b c o .O = o := rfl

@[simp] theorem mstk_set_I (i i' : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    Function.update (mstk i a b c o) .I i' = mstk i' a b c o := by
  funext k; cases k <;> simp [mstk]
@[simp] theorem mstk_set_A (i : List (Bool ⊕ Bool)) (a a' b c o : List Bool) :
    Function.update (mstk i a b c o) .A a' = mstk i a' b c o := by
  funext k; cases k <;> simp [mstk]
@[simp] theorem mstk_set_B (i : List (Bool ⊕ Bool)) (a b b' c o : List Bool) :
    Function.update (mstk i a b c o) .B b' = mstk i a b' c o := by
  funext k; cases k <;> simp [mstk]
@[simp] theorem mstk_set_C (i : List (Bool ⊕ Bool)) (a b c c' o : List Bool) :
    Function.update (mstk i a b c o) .C c' = mstk i a b c' o := by
  funext k; cases k <;> simp [mstk]
@[simp] theorem mstk_set_O (i : List (Bool ⊕ Bool)) (a b c o o' : List Bool) :
    Function.update (mstk i a b c o) .O o' = mstk i a b c o' := by
  funext k; cases k <;> simp [mstk]

theorem mstk_start (i : List (Bool ⊕ Bool)) :
    mstk i [] [] [] [] = Function.update (fun _ => [] : ∀ k, List (MulΓ k)) .I i := by
  funext k; cases k <;> simp [mstk]

theorem mstk_end (o : List Bool) :
    mstk [] [] [] [] o = Function.update (fun _ => [] : ∀ k, List (MulΓ k)) .O o := by
  funext k; cases k <;> simp [mstk]

/-- Configurations of the machine. -/
abbrev MulCfg : Type := TM2.Cfg MulΓ MulL (Option Bool)

/-- One step of the machine on an optional configuration. -/
abbrev mulStep : Option MulCfg → Option MulCfg := flip bind (TM2.step mulProg)

/-! ### Single steps -/

theorem split_inl (s : Option Bool) (y : Bool) (i : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    mulStep (some ⟨some .split, s, mstk (Sum.inl y :: i) a b c o⟩) =
      some ⟨some .split, some true, mstk i (true :: a) b c o⟩ := by
  simp [mulStep, flip, TM2.step, mulProg, TM2.stepAux]

theorem split_inr (s : Option Bool) (y : Bool) (i : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    mulStep (some ⟨some .split, s, mstk (Sum.inr y :: i) a b c o⟩) =
      some ⟨some .split, some false, mstk i a (true :: b) c o⟩ := by
  simp [mulStep, flip, TM2.step, mulProg, TM2.stepAux]

theorem split_nil (s : Option Bool) (a b c o : List Bool) :
    mulStep (some ⟨some .split, s, mstk [] a b c o⟩) =
      some ⟨some .outer, none, mstk [] a b c o⟩ := by
  simp [mulStep, flip, TM2.step, mulProg, TM2.stepAux]

theorem outer_cons (s : Option Bool) (y : Bool) (i : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    mulStep (some ⟨some .outer, s, mstk i (y :: a) b c o⟩) =
      some ⟨some .copy, some y, mstk i a b c o⟩ := by
  simp [mulStep, flip, TM2.step, mulProg, TM2.stepAux]

theorem outer_nil (s : Option Bool) (i : List (Bool ⊕ Bool)) (b c o : List Bool) :
    mulStep (some ⟨some .outer, s, mstk i [] b c o⟩) =
      some ⟨some .clean, none, mstk i [] b c o⟩ := by
  simp [mulStep, flip, TM2.step, mulProg, TM2.stepAux]

theorem copy_cons (s : Option Bool) (y : Bool) (i : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    mulStep (some ⟨some .copy, s, mstk i a (y :: b) c o⟩) =
      some ⟨some .copy, some y, mstk i a b (true :: c) (true :: o)⟩ := by
  simp [mulStep, flip, TM2.step, mulProg, TM2.stepAux]

theorem copy_nil (s : Option Bool) (i : List (Bool ⊕ Bool)) (a c o : List Bool) :
    mulStep (some ⟨some .copy, s, mstk i a [] c o⟩) =
      some ⟨some .back, none, mstk i a [] c o⟩ := by
  simp [mulStep, flip, TM2.step, mulProg, TM2.stepAux]

theorem back_cons (s : Option Bool) (y : Bool) (i : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    mulStep (some ⟨some .back, s, mstk i a b (y :: c) o⟩) =
      some ⟨some .back, some y, mstk i a (true :: b) c o⟩ := by
  simp [mulStep, flip, TM2.step, mulProg, TM2.stepAux]

theorem back_nil (s : Option Bool) (i : List (Bool ⊕ Bool)) (a b o : List Bool) :
    mulStep (some ⟨some .back, s, mstk i a b [] o⟩) =
      some ⟨some .outer, none, mstk i a b [] o⟩ := by
  simp [mulStep, flip, TM2.step, mulProg, TM2.stepAux]

theorem clean_cons (s : Option Bool) (y : Bool) (i : List (Bool ⊕ Bool)) (a b c o : List Bool) :
    mulStep (some ⟨some .clean, s, mstk i a (y :: b) c o⟩) =
      some ⟨some .clean, some y, mstk i a b c o⟩ := by
  simp [mulStep, flip, TM2.step, mulProg, TM2.stepAux]

theorem clean_nil (s : Option Bool) (i : List (Bool ⊕ Bool)) (a c o : List Bool) :
    mulStep (some ⟨some .clean, s, mstk i a [] c o⟩) =
      some ⟨none, none, mstk i a [] c o⟩ := by
  simp [mulStep, flip, TM2.step, mulProg, TM2.stepAux]

/-! ### Loops -/

/-- A stack of `n` copies of `true`. -/
abbrev rep (n : ℕ) : List Bool := List.replicate n true

theorem rep_succ (n : ℕ) : true :: rep n = rep (n + 1) := rfl

theorem splitLoopW (a : List Bool) :
    ∀ (w : List Bool) (b : ℕ) (s : Option Bool),
      mulStep^[w.length + 1] (some ⟨some .split, s, mstk (w.map Sum.inr) a (rep b) [] []⟩) =
        some ⟨some .outer, none, mstk [] a (rep (w.length + b)) [] []⟩ := by
  intro w
  induction w with
  | nil => intro b s; simpa using split_nil s a (rep b) [] []
  | cons y w ih =>
    intro b s
    rw [List.length_cons, Function.iterate_succ_apply, List.map_cons, split_inr, rep_succ, ih]
    rw [show w.length + (b + 1) = w.length + 1 + b from by omega]

theorem splitLoopX (w : List Bool) :
    ∀ (x : List Bool) (a : ℕ) (s : Option Bool),
      mulStep^[x.length + (w.length + 1)]
          (some ⟨some .split, s, mstk (x.map Sum.inl ++ w.map Sum.inr) (rep a) [] [] []⟩) =
        some ⟨some .outer, none, mstk [] (rep (x.length + a)) (rep w.length) [] []⟩ := by
  intro x
  induction x with
  | nil =>
    intro a s
    simpa using splitLoopW (rep a) w 0 s
  | cons y x ih =>
    intro a s
    rw [List.length_cons, show x.length + 1 + (w.length + 1) = (x.length + (w.length + 1)) + 1
      from by omega, Function.iterate_succ_apply, List.map_cons, List.cons_append, split_inl,
      rep_succ, ih]
    rw [show x.length + (a + 1) = x.length + 1 + a from by omega]

theorem copyLoop (a : List Bool) :
    ∀ (b c o : ℕ) (s : Option Bool),
      mulStep^[b + 1] (some ⟨some .copy, s, mstk [] a (rep b) (rep c) (rep o)⟩) =
        some ⟨some .back, none, mstk [] a [] (rep (b + c)) (rep (b + o))⟩ := by
  intro b
  induction b with
  | zero => intro c o s; simpa using copy_nil s [] a (rep c) (rep o)
  | succ b ih =>
    intro c o s
    rw [Function.iterate_succ_apply, ← rep_succ b, copy_cons, rep_succ, rep_succ, ih]
    rw [show b + (c + 1) = b + 1 + c from by omega, show b + (o + 1) = b + 1 + o from by omega]

theorem backLoop (a o : List Bool) :
    ∀ (c b : ℕ) (s : Option Bool),
      mulStep^[c + 1] (some ⟨some .back, s, mstk [] a (rep b) (rep c) o⟩) =
        some ⟨some .outer, none, mstk [] a (rep (c + b)) [] o⟩ := by
  intro c
  induction c with
  | zero => intro b s; simpa using back_nil s [] a (rep b) o
  | succ c ih =>
    intro b s
    rw [Function.iterate_succ_apply, ← rep_succ c, back_cons, rep_succ, ih]
    rw [show c + (b + 1) = c + 1 + b from by omega]

theorem outerLoop (b : ℕ) :
    ∀ (a o : ℕ) (s : Option Bool),
      mulStep^[a * (2 * b + 3) + 1] (some ⟨some .outer, s, mstk [] (rep a) (rep b) [] (rep o)⟩) =
        some ⟨some .clean, none, mstk [] [] (rep b) [] (rep (a * b + o))⟩ := by
  intro a
  induction a with
  | zero => intro o s; simpa using outer_nil s [] (rep b) [] (rep o)
  | succ a ih =>
    intro o s
    rw [show (a + 1) * (2 * b + 3) + 1 = (a * (2 * b + 3) + 1) + ((b + 1) + ((b + 1) + 1))
      from by ring, Function.iterate_add_apply mulStep (a * (2 * b + 3) + 1),
      Function.iterate_add_apply mulStep (b + 1) ((b + 1) + 1),
      Function.iterate_succ_apply mulStep (b + 1), ← rep_succ a, outer_cons]
    have h1 : mulStep^[b + 1]
        (some ⟨some .copy, some true, mstk [] (rep a) (rep b) [] (rep o)⟩) =
        some ⟨some .back, none, mstk [] (rep a) [] (rep b) (rep (b + o))⟩ :=
      copyLoop (rep a) b 0 o (some true)
    rw [h1]
    have h2 : mulStep^[b + 1]
        (some ⟨some .back, none, mstk [] (rep a) [] (rep b) (rep (b + o))⟩) =
        some ⟨some .outer, none, mstk [] (rep a) (rep b) [] (rep (b + o))⟩ :=
      backLoop (rep a) (rep (b + o)) b 0 none
    rw [h2, ih]
    rw [show a * b + (b + o) = (a + 1) * b + o from by ring]

theorem cleanLoop (o : List Bool) :
    ∀ (b : ℕ) (s : Option Bool),
      mulStep^[b + 1] (some ⟨some .clean, s, mstk [] [] (rep b) [] o⟩) =
        some ⟨none, none, mstk [] [] [] [] o⟩ := by
  intro b
  induction b with
  | zero => intro s; simpa using clean_nil s [] [] [] o
  | succ b ih =>
    intro s
    rw [Function.iterate_succ_apply, ← rep_succ b, clean_cons, ih]

/-- The number of steps of the machine on the pair `(x, w)`. -/
def mulSteps (x w : ℕ) : ℕ := (w + 1) + ((x * (2 * w + 3) + 1) + (x + (w + 1)))

theorem mul_run (x w : List Bool) :
    (flip bind (TM2.step mulProg))^[mulSteps x.length w.length]
        (some (initList mulTM (x.map Sum.inl ++ w.map Sum.inr))) =
      some (haltList mulTM (rep (x.length * w.length))) := by
  refine (congrArg (fun c => (flip bind (TM2.step mulProg))^[mulSteps x.length w.length]
    (some c)) (initList_eq mulTM _)).trans
    (Eq.trans ?_ (congrArg some (haltList_eq mulTM _)).symm)
  show mulStep^[mulSteps x.length w.length]
    (some (⟨some .split, none, Function.update (fun _ => []) .I
      (x.map Sum.inl ++ w.map Sum.inr)⟩ : MulCfg)) =
    some (⟨none, none, Function.update (fun _ => []) .O (rep (x.length * w.length))⟩ : MulCfg)
  rw [← mstk_start, ← mstk_end, mulSteps, Function.iterate_add_apply mulStep (w.length + 1),
    Function.iterate_add_apply mulStep (x.length * (2 * w.length + 3) + 1)]
  have h1 : mulStep^[x.length + (w.length + 1)]
      (some ⟨some .split, none, mstk (x.map Sum.inl ++ w.map Sum.inr) [] [] [] []⟩) =
      some ⟨some .outer, none, mstk [] (rep x.length) (rep w.length) [] []⟩ :=
    splitLoopX w x 0 none
  rw [h1]
  have h2 : mulStep^[x.length * (2 * w.length + 3) + 1]
      (some ⟨some .outer, none, mstk [] (rep x.length) (rep w.length) [] []⟩) =
      some ⟨some .clean, none, mstk [] [] (rep w.length) [] (rep (x.length * w.length))⟩ :=
    outerLoop w.length x.length 0 none
  rw [h2, cleanLoop]

/-- The product of the lengths of a pair of strings, written in unary, is computable in
quadratic time. -/
theorem mul_polyTime :
    Nonempty (Turing.TM2ComputableInPolyTime PEqualNP.Library.encodePair
      (fun x : List Bool => x)
      (fun p : List Bool × List Bool => List.replicate (p.1.length * p.2.length) true)) := by
  exact ⟨{
    tm := mulTM
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 5 * Polynomial.X + Polynomial.C 3
    outputsFun := fun p =>
      { steps := mulSteps p.1.length p.2.length
        evals_in_steps := by
          have hm : ∀ (γ : Type) (l : List γ), List.map (Equiv.refl γ).invFun l = l :=
            fun γ l => by simp
          have := mul_run p.1 p.2
          exact (congrArg (fun l => (flip bind (TM2.step mulProg))^[mulSteps p.1.length
            p.2.length] (some (initList mulTM l))) (hm _ (encodePair p))).trans
            (this.trans (congrArg (fun l => some (haltList mulTM l)) (hm Bool _).symm))
        steps_le_m := by
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X, Polynomial.eval_pow, encodePair, List.length_append,
            List.length_map, mulSteps]
          nlinarith [Nat.zero_le (p.1.length * p.1.length),
            Nat.zero_le (p.2.length * p.2.length), Nat.zero_le (p.1.length * p.2.length)] } }⟩

end PEqualNP.Library.Machines
end


-- ==== PEqualNP.Library.Machines.Clock
section

/-!
# A polynomial clock

Helper module (proofs only, no statement may use it).

For every polynomial `p` with natural coefficients, the function sending a string `x` to
`p (|x|)` copies of `true` is computable in polynomial time, provided every constant function
on strings is. The proof builds powers by repeated multiplication of lengths, monomials by one
more multiplication with a constant string, and sums by concatenation.
-/

namespace PEqualNP.Library.Machines

open PEqualNP.Library

/-- Multiplying the output lengths of two computable functions. -/
private theorem cpt_mul_bm51 {f g : List Bool → List Bool}
    (hf : PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x)
      (fun x : List Bool => x) f)
    (hg : PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x)
      (fun x : List Bool => x) g) :
    PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun x : List Bool => List.replicate ((f x).length * (g x).length) true) :=
  cpt_comp (cpt_pair hf hg) mul_polyTime

/-- The clock for a power of the input length. -/
private theorem pow_polyTime_bm51
    (hconst : ∀ l : List Bool, PEqualNP.Library.ComputableInPolyTime
      (fun x : List Bool => x) (fun x : List Bool => x) (fun _ : List Bool => l))
    (n : ℕ) :
    PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun x : List Bool => List.replicate (x.length ^ n) true) := by
  induction n with
  | zero => simpa using hconst [true]
  | succ n ih =>
    have h := cpt_mul_bm51 cpt_id ih
    have e : (fun x : List Bool =>
        List.replicate (x.length * (List.replicate (x.length ^ n) true).length) true) =
        (fun x : List Bool => List.replicate (x.length ^ (n + 1)) true) := by
      funext x
      rw [List.length_replicate, pow_succ, Nat.mul_comm]
    rw [← e]
    exact h

/-- The clock: `p (|x|)` copies of `true`, for a polynomial `p`. -/
theorem clock_polyTime
    (hconst : ∀ l : List Bool, PEqualNP.Library.ComputableInPolyTime
      (fun x : List Bool => x) (fun x : List Bool => x) (fun _ : List Bool => l))
    (p : Polynomial ℕ) :
    PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun x : List Bool => List.replicate (p.eval x.length) true) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have h := cpt_comp (cpt_pair hp hq) cpt_append
    have e : (fun x : List Bool => List.replicate (p.eval x.length) true ++
        List.replicate (q.eval x.length) true) =
        (fun x : List Bool => List.replicate ((p + q).eval x.length) true) := by
      funext x
      rw [Polynomial.eval_add, List.replicate_add]
    rw [← e]
    exact h
  | monomial n a =>
    have h := cpt_mul_bm51 (hconst (List.replicate a true)) (pow_polyTime_bm51 hconst n)
    have e : (fun x : List Bool => List.replicate ((List.replicate a true).length *
        (List.replicate (x.length ^ n) true).length) true) =
        (fun x : List Bool =>
          List.replicate ((Polynomial.monomial n a).eval x.length) true) := by
      funext x
      rw [List.length_replicate, List.length_replicate, Polynomial.eval_monomial]
    rw [← e]
    exact h

end PEqualNP.Library.Machines
end


-- ==== PEqualNP.Library.Machines.ConstList
section

/-!
# A machine that erases its input and writes a fixed string

Helper module (proofs only, no statement may use it). One stack of bits, used for both input and
output. The single labelled statement pops one symbol; if there was one it loops, otherwise it
pushes the whole fixed string (last symbol first) and halts. On an input of length `n` it halts
after `n + 1` steps.
-/

namespace PEqualNP.Library.Machines

open Turing

/-- Push the symbols of a list one after the other, then halt. -/
def pushList : List Bool → TM2.Stmt (fun _ : Unit => Bool) Unit Bool
  | [] => .halt
  | a :: l => .push () (fun _ => a) (pushList l)

/-- The program: erase the input, then write `l`. -/
def constListProg (l : List Bool) : Unit → TM2.Stmt (fun _ : Unit => Bool) Unit Bool :=
  fun _ => .pop () (fun _ o => o.isSome)
    (.branch (fun s => s)
      (.load (fun _ => false) (.goto fun _ => ()))
      (pushList l.reverse))

/-- The machine. -/
def constList (l : List Bool) : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  m := constListProg l

/-- Configurations of the machine. -/
abbrev CLCfg : Type := TM2.Cfg (fun _ : Unit => Bool) Unit Bool

theorem update_unit (S T : List Bool) :
    Function.update (fun _ : Unit => S) () T = fun _ => T := by
  funext k
  simp

theorem pushList_stepAux (l : List Bool) (v : Bool) (S : List Bool) :
    TM2.stepAux (pushList l) v (fun _ : Unit => S) =
      (⟨none, v, fun _ => l.reverse ++ S⟩ : CLCfg) := by
  induction l generalizing S with
  | nil => rfl
  | cons a l ih =>
    simp only [pushList, TM2.stepAux]
    rw [update_unit, ih]
    simp

theorem constList_cons (l : List Bool) (x : Bool) (a : List Bool) :
    TM2.step (constListProg l) (⟨some (), false, fun _ => x :: a⟩ : CLCfg) =
      some ⟨some (), false, fun _ => a⟩ := by
  simp only [TM2.step, constListProg, TM2.stepAux]
  rw [update_unit]
  simp

theorem constList_nil (l : List Bool) :
    TM2.step (constListProg l) (⟨some (), false, fun _ => []⟩ : CLCfg) =
      some ⟨none, false, fun _ => l⟩ := by
  simp only [TM2.step, constListProg, TM2.stepAux]
  rw [update_unit]
  simp only [List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil]
  rw [pushList_stepAux]
  simp

theorem constList_loop (l : List Bool) (a : List Bool) :
    (flip bind (TM2.step (constListProg l)))^[a.length + 1]
        (some (⟨some (), false, fun _ => a⟩ : CLCfg)) =
      some ⟨none, false, fun _ => l⟩ := by
  induction a with
  | nil => exact constList_nil l
  | cons x a ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have e : flip bind (TM2.step (constListProg l))
        (some (⟨some (), false, fun _ => x :: a⟩ : CLCfg)) =
        some ⟨some (), false, fun _ => a⟩ := constList_cons l x a
    rw [e, ih]

theorem constList_run (l : List Bool) (a : List Bool) :
    (flip bind (TM2.step (constListProg l)))^[a.length + 1]
        (some (initList (constList l) a)) = some (haltList (constList l) l) := by
  refine (congrArg (fun c => (flip bind (TM2.step (constListProg l)))^[a.length + 1]
    (some c)) (initList_eq (constList l) a)).trans
    (Eq.trans ?_ (congrArg some (haltList_eq (constList l) l)).symm)
  show (flip bind (TM2.step (constListProg l)))^[a.length + 1]
    (some (⟨some (), false, Function.update (fun _ => []) () a⟩ : CLCfg)) =
    some (⟨none, false, Function.update (fun _ => []) () l⟩ : CLCfg)
  rw [update_unit, update_unit]
  exact constList_loop l a

/-- The constant function to a fixed binary string is computable in `n + 1` steps. -/
theorem constList_polyTime (l : List Bool) :
    Nonempty (Turing.TM2ComputableInPolyTime (fun x : List Bool => x)
      (fun x : List Bool => x) (fun _ : List Bool => l)) :=
  ⟨{
    tm := constList l
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := Polynomial.X + 1
    outputsFun := fun a =>
      { steps := a.length + 1
        evals_in_steps := by
          have hm : ∀ l : List Bool, List.map (Equiv.refl Bool).invFun l = l := fun l => by simp
          exact (congrArg (fun x => (flip bind (TM2.step (constListProg l)))^[a.length + 1]
            (some (initList (constList l) x))) (hm a)).trans
            ((constList_run l a).trans
              (congrArg (fun x => some (haltList (constList l) x)) (hm l).symm))
        steps_le_m := by simp } }⟩

end PEqualNP.Library.Machines
end


-- ==== PEqualNP.Library.Helpers.ExpDoubling
section

/-!
# A machine that writes `2 ^ |x|` ones

Helper module (proofs only, no statement may use it).

Three stacks of bits: the input `I`, a temporary stack `B` and the output `O`.

* Label `start`: push one `true` on the output.
* Label `outer`: pop one symbol of the input; when the input is empty, halt.
* Label `dbl`: move the output to `B`, two symbols for each one.
* Label `back`: move `B` back to the output, then return to `outer`.

On an input of length `m` it takes `3 * 2 ^ m + 3 * m - 1` steps.
-/

namespace PEqualNP.Library.Helpers

open Turing PEqualNP.Library.Machines

/-- The stacks of the doubling machine. -/
inductive DblK
  | I | B | O
  deriving DecidableEq

instance : Fintype DblK :=
  Fintype.ofList [.I, .B, .O] (fun x => by cases x <;> simp)

/-- The labels of the doubling machine. -/
inductive DblL
  | start | outer | dbl | back
  deriving DecidableEq

instance : Fintype DblL :=
  Fintype.ofList [.start, .outer, .dbl, .back] (fun x => by cases x <;> simp)

/-- Stack alphabets: all bits. -/
@[reducible] def DblΓ : DblK → Type := fun _ => Bool

/-- The program. -/
def dblProg : DblL → TM2.Stmt DblΓ DblL (Option Bool)
  | .start => .push .O (fun _ => true) (.goto fun _ => .outer)
  | .outer =>
    .pop .I (fun _ o => o)
      (.branch (fun s => s.isSome)
        (.goto fun _ => .dbl)
        .halt)
  | .dbl =>
    .pop .O (fun _ o => o)
      (.branch (fun s => s.isSome)
        (.push .B (fun _ => true) (.push .B (fun _ => true) (.goto fun _ => .dbl)))
        (.goto fun _ => .back))
  | .back =>
    .pop .B (fun _ o => o)
      (.branch (fun s => s.isSome)
        (.push .O (fun _ => true) (.goto fun _ => .back))
        (.goto fun _ => .outer))

/-- The machine. -/
def dblTM : FinTM2 where
  K := DblK
  k₀ := .I
  k₁ := .O
  Γ := DblΓ
  Λ := DblL
  main := .start
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := dblProg

/-- All three stacks. -/
def dstk (i b o : List Bool) : ∀ k, List (DblΓ k)
  | .I => i
  | .B => b
  | .O => o

@[simp] theorem dstk_set_I (i i' b o : List Bool) :
    Function.update (dstk i b o) .I i' = dstk i' b o := by
  funext k; cases k <;> simp [dstk]
@[simp] theorem dstk_set_B (i b b' o : List Bool) :
    Function.update (dstk i b o) .B b' = dstk i b' o := by
  funext k; cases k <;> simp [dstk]
@[simp] theorem dstk_set_O (i b o o' : List Bool) :
    Function.update (dstk i b o) .O o' = dstk i b o' := by
  funext k; cases k <;> simp [dstk]

theorem dstk_start (i : List Bool) :
    dstk i [] [] = Function.update (fun _ => [] : ∀ k, List (DblΓ k)) .I i := by
  funext k; cases k <;> simp [dstk]

theorem dstk_end (o : List Bool) :
    dstk [] [] o = Function.update (fun _ => [] : ∀ k, List (DblΓ k)) .O o := by
  funext k; cases k <;> simp [dstk]

/-- Configurations of the machine. -/
abbrev DblCfg : Type := TM2.Cfg DblΓ DblL (Option Bool)

/-- One step of the machine on an optional configuration. -/
abbrev dblStep : Option DblCfg → Option DblCfg := flip bind (TM2.step dblProg)

/-! ### Single steps -/

theorem d_start (s : Option Bool) (i b o : List Bool) :
    dblStep (some ⟨some .start, s, dstk i b o⟩) =
      some ⟨some .outer, s, dstk i b (true :: o)⟩ := by
  simp [dblStep, flip, TM2.step, dblProg, TM2.stepAux, dstk]

theorem d_outer_cons (s : Option Bool) (y : Bool) (i b o : List Bool) :
    dblStep (some ⟨some .outer, s, dstk (y :: i) b o⟩) =
      some ⟨some .dbl, some y, dstk i b o⟩ := by
  simp [dblStep, flip, TM2.step, dblProg, TM2.stepAux, dstk]

theorem d_outer_nil (s : Option Bool) (b o : List Bool) :
    dblStep (some ⟨some .outer, s, dstk [] b o⟩) =
      some ⟨none, none, dstk [] b o⟩ := by
  simp [dblStep, flip, TM2.step, dblProg, TM2.stepAux, dstk]

theorem d_dbl_cons (s : Option Bool) (y : Bool) (i b o : List Bool) :
    dblStep (some ⟨some .dbl, s, dstk i b (y :: o)⟩) =
      some ⟨some .dbl, some y, dstk i (true :: true :: b) o⟩ := by
  simp [dblStep, flip, TM2.step, dblProg, TM2.stepAux, dstk]

theorem d_dbl_nil (s : Option Bool) (i b : List Bool) :
    dblStep (some ⟨some .dbl, s, dstk i b []⟩) =
      some ⟨some .back, none, dstk i b []⟩ := by
  simp [dblStep, flip, TM2.step, dblProg, TM2.stepAux, dstk]

theorem d_back_cons (s : Option Bool) (y : Bool) (i b o : List Bool) :
    dblStep (some ⟨some .back, s, dstk i (y :: b) o⟩) =
      some ⟨some .back, some y, dstk i b (true :: o)⟩ := by
  simp [dblStep, flip, TM2.step, dblProg, TM2.stepAux, dstk]

theorem d_back_nil (s : Option Bool) (i o : List Bool) :
    dblStep (some ⟨some .back, s, dstk i [] o⟩) =
      some ⟨some .outer, none, dstk i [] o⟩ := by
  simp [dblStep, flip, TM2.step, dblProg, TM2.stepAux, dstk]

/-! ### Loops -/

/-- A stack of `n` copies of `true`. -/
abbrev drep (n : ℕ) : List Bool := List.replicate n true

theorem drep_succ (n : ℕ) : true :: drep n = drep (n + 1) := rfl

theorem dblLoop (i : List Bool) :
    ∀ (L b : ℕ) (s : Option Bool),
      dblStep^[L + 1] (some ⟨some .dbl, s, dstk i (drep b) (drep L)⟩) =
        some ⟨some .back, none, dstk i (drep (2 * L + b)) []⟩ := by
  intro L
  induction L with
  | zero => intro b s; simpa using d_dbl_nil s i (drep b)
  | succ L ih =>
    intro b s
    rw [Function.iterate_succ_apply, ← drep_succ L, d_dbl_cons, drep_succ, drep_succ, ih]
    rw [show 2 * L + (b + 1 + 1) = 2 * (L + 1) + b from by omega]

theorem backLoop (i : List Bool) :
    ∀ (c o : ℕ) (s : Option Bool),
      dblStep^[c + 1] (some ⟨some .back, s, dstk i (drep c) (drep o)⟩) =
        some ⟨some .outer, none, dstk i [] (drep (c + o))⟩ := by
  intro c
  induction c with
  | zero => intro o s; simpa using d_back_nil s i (drep o)
  | succ c ih =>
    intro o s
    rw [Function.iterate_succ_apply, ← drep_succ c, d_back_cons, drep_succ, ih]
    rw [show c + (o + 1) = c + 1 + o from by omega]

/-- Steps of the outer loop on `m` remaining input symbols and `L` output symbols. -/
def osteps : ℕ → ℕ → ℕ
  | 0, _ => 1
  | m + 1, L => osteps m (2 * L) + ((2 * L + 1) + ((L + 1) + 1))

theorem osteps_eq : ∀ m L, osteps m L + 3 * L = 3 * 2 ^ m * L + 3 * m + 1 := by
  intro m
  induction m with
  | zero => intro L; simp [osteps]; ring
  | succ m ih =>
    intro L
    have h := ih (2 * L)
    simp only [osteps]
    rw [pow_succ]
    nlinarith [h]

theorem outerLoop : ∀ (i : List Bool) (L : ℕ) (s : Option Bool),
    dblStep^[osteps i.length L] (some ⟨some .outer, s, dstk i [] (drep L)⟩) =
      some ⟨none, none, dstk [] [] (drep (2 ^ i.length * L))⟩ := by
  intro i
  induction i with
  | nil => intro L s; simpa [osteps] using d_outer_nil s [] (drep L)
  | cons y i ih =>
    intro L s
    rw [List.length_cons, osteps, Function.iterate_add_apply,
      Function.iterate_add_apply dblStep (2 * L + 1),
      Function.iterate_succ_apply dblStep (L + 1), d_outer_cons]
    have h1 : dblStep^[L + 1] (some ⟨some .dbl, some y, dstk i (drep 0) (drep L)⟩) =
        some ⟨some .back, none, dstk i (drep (2 * L + 0)) []⟩ := dblLoop i L 0 (some y)
    simp only [drep, List.replicate_zero, Nat.add_zero] at h1
    rw [h1]
    have h2 : dblStep^[2 * L + 1]
        (some ⟨some .back, none, dstk i (drep (2 * L)) (drep 0)⟩) =
        some ⟨some .outer, none, dstk i [] (drep (2 * L + 0))⟩ := backLoop i (2 * L) 0 none
    simp only [drep, List.replicate_zero, Nat.add_zero] at h2
    rw [h2]
    have h3 := ih (2 * L) none
    simp only [drep] at h3
    rw [show 2 ^ (i.length + 1) * L = 2 ^ i.length * (2 * L) by ring]
    exact h3

theorem dbl_run (x : List Bool) :
    (flip bind (TM2.step dblProg))^[osteps x.length 1 + 1]
        (some (initList dblTM x)) =
      some (haltList dblTM (drep (2 ^ x.length))) := by
  refine (congrArg (fun c => (flip bind (TM2.step dblProg))^[osteps x.length 1 + 1]
    (some c)) (initList_eq dblTM _)).trans
    (Eq.trans ?_ (congrArg some (haltList_eq dblTM _)).symm)
  show dblStep^[osteps x.length 1 + 1]
    (some (⟨some .start, none, Function.update (fun _ => []) .I x⟩ : DblCfg)) =
    some (⟨none, none, Function.update (fun _ => []) .O (drep (2 ^ x.length))⟩ : DblCfg)
  rw [← dstk_start, ← dstk_end, Function.iterate_succ_apply, d_start]
  have h := outerLoop x 1 none
  simp only [Nat.mul_one] at h
  exact h

/-- The time bound of the doubling machine. -/
def dblTime (m : ℕ) : ℕ := 3 * 2 ^ m + 3 * m

theorem dblTime_mono : Monotone dblTime := by
  intro a b h
  unfold dblTime
  have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) h
  omega

/-- The function `x ↦ 2 ^ |x|` ones is computable within `3 * 2 ^ n + 3 * n` steps. -/
theorem dbl_time :
    PEqualNP.Library.ComputableInTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun x : List Bool => List.replicate (2 ^ x.length) true) dblTime := by
  refine ⟨{
    tm := dblTM
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := dblTime
    outputsFun := fun x =>
      { steps := osteps x.length 1 + 1
        evals_in_steps := by
          have hm : ∀ l : List Bool, List.map (Equiv.refl Bool).invFun l = l :=
            fun l => by simp
          have := dbl_run x
          exact (congrArg (fun l => (flip bind (TM2.step dblProg))^[osteps x.length 1 + 1]
            (some (initList dblTM l))) (hm x)).trans
            (this.trans (congrArg (fun l => some (haltList dblTM l)) (hm _).symm))
        steps_le_m := by
          have := osteps_eq x.length 1
          simp only [dblTime]
          omega } }, fun _ => le_rfl⟩

end PEqualNP.Library.Helpers
end


-- ==== PEqualNP.Library.Helpers.PolyExp
section

/-!
# Helper module (proofs only): polynomial bounds below an exponential

This is a helper module: it contains only auxiliary lemmas used in proofs of library lemmas,
and no definitions.

* `polynomial_le_pow_add`: every polynomial with natural coefficients is below `n ^ k + k`
  for some `k`.
* `polynomial_le_two_pow_pow_add`: hence below `2 ^ (n ^ k) + k` for some `k`.
-/

namespace PEqualNP.Library.Helpers

/-- Every polynomial with natural coefficients is below `n ^ k + k` for some `k`. -/
theorem polynomial_le_pow_add (p : Polynomial ℕ) :
    ∃ k : ℕ, ∀ n : ℕ, Polynomial.eval n p ≤ n ^ k + k := by
  have small : ∀ (n e : ℕ), n < 2 → n ^ e ≤ 1 := fun n e hn => by
    have := Nat.pow_le_pow_left (show n ≤ 1 by omega) e
    rwa [Nat.one_pow] at this
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨a + b + 2, fun n => ?_⟩
    rw [Polynomial.eval_add]
    have h1 := ha n
    have h2 := hb n
    rcases Nat.lt_or_ge n 2 with hn | hn
    · have e1 := small n a hn
      have e2 := small n b hn
      omega
    · have pa : n ^ a ≤ n ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)
      have pb : n ^ b ≤ n ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)
      have ps : n ^ (a + b + 1) = n ^ (a + b) * n := Nat.pow_succ ..
      have pt : n ^ (a + b + 1) ≤ n ^ (a + b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have : 2 * n ^ (a + b) ≤ n ^ (a + b) * n := by
        rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hn
      omega
  | monomial d c =>
    refine ⟨d + c, fun n => ?_⟩
    rw [Polynomial.eval_monomial]
    rcases Nat.lt_or_ge n 2 with hn | hn
    · have e1 := small n d hn
      calc c * n ^ d ≤ c * 1 := Nat.mul_le_mul_left _ e1
        _ ≤ n ^ (d + c) + (d + c) := by omega
    · have hc : c ≤ n ^ c := (Nat.lt_pow_self (by omega)).le
      calc c * n ^ d ≤ n ^ c * n ^ d := Nat.mul_le_mul_right _ hc
        _ = n ^ (d + c) := by rw [Nat.add_comm, Nat.pow_add]
        _ ≤ n ^ (d + c) + (d + c) := Nat.le_add_right _ _

/-- Every polynomial with natural coefficients is below `2 ^ (n ^ k) + k` for some `k`. -/
theorem polynomial_le_two_pow_pow_add (p : Polynomial ℕ) :
    ∃ k : ℕ, ∀ n : ℕ, Polynomial.eval n p ≤ 2 ^ (n ^ k) + k := by
  obtain ⟨k, hk⟩ := polynomial_le_pow_add p
  exact ⟨k, fun n => (hk n).trans (Nat.add_le_add_right Nat.lt_two_pow_self.le k)⟩

end PEqualNP.Library.Helpers
end


-- ==== PEqualNP.Library.Helpers.PolyBelowExp
section

/-!
# A polynomial is below `2 ^ (n ^ k)` up to constants, for `k ≥ 1`

Helper module (proofs only, no statement may use it).
-/

namespace PEqualNP.Library.Helpers

open Filter Topology

/-- A power of `n` is below `2 ^ n` plus a constant. -/
theorem pow_le_two_pow_add_const (d : ℕ) : ∃ C : ℕ, ∀ n : ℕ, n ^ d ≤ 2 ^ n + C := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1 : ℝ) < 2)
  have hev := h.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨N ^ d, fun n => ?_⟩
  rcases Nat.lt_or_ge n N with hn | hn
  · exact (Nat.pow_le_pow_left hn.le d).trans (Nat.le_add_left _ _)
  · have h1 := hN n hn
    have hpos : (0 : ℝ) < 2 ^ n := by positivity
    rw [div_le_one hpos] at h1
    have h2 : n ^ d ≤ 2 ^ n := by exact_mod_cast h1
    exact h2.trans (Nat.le_add_right _ _)

/-- A polynomial with natural coefficients is below `2 ^ (n ^ k)` plus a constant, `k ≥ 1`. -/
theorem polynomial_le_two_pow_pow_add_const (p : Polynomial ℕ) (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℕ, ∀ n : ℕ, p.eval n ≤ 2 ^ (n ^ k) + C := by
  obtain ⟨d, hd⟩ := polynomial_le_pow_add p
  obtain ⟨C, hC⟩ := pow_le_two_pow_add_const d
  refine ⟨C + d, fun n => ?_⟩
  have h1 := hd n
  have h2 := hC n
  have h3 : 2 ^ n ≤ 2 ^ (n ^ k) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.le_self_pow (by omega) n)
  omega

end PEqualNP.Library.Helpers
end


-- ==== PEqualNP.Library.L083
section

/-- For `k ≥ 1`, `2 ^ (|x| ^ k)` ones can be written within `c * 2 ^ (n ^ k) + c` steps. -/
theorem PEqualNP.Library.L083 : ∀ k : ℕ, 1 ≤ k → ∃ c : ℕ, PEqualNP.Library.ComputableInTime (fun x : List Bool => x) (fun x : List Bool => x) (fun x : List Bool => List.replicate (2 ^ (x.length ^ k)) true) (fun n : ℕ => c * 2 ^ (n ^ k) + c) := by
  intro k hk
  have h1 := PEqualNP.Library.Machines.clock_polyTime
    PEqualNP.Library.Machines.constList_polyTime (Polynomial.X ^ k)
  obtain ⟨p, hp⟩ := PEqualNP.Library.Machines.time_of_polyTime h1
  obtain ⟨C, hC⟩ := PEqualNP.Library.Helpers.polynomial_le_two_pow_pow_add_const p k hk
  have h := PEqualNP.Library.Machines.comp_time (fun x : List Bool => x)
    (fun x : List Bool => x) (fun x : List Bool => x)
    (fun x : List Bool => List.replicate ((Polynomial.X ^ k : Polynomial ℕ).eval x.length) true)
    (fun x : List Bool => List.replicate (2 ^ x.length) true)
    (fun n => p.eval n) PEqualNP.Library.Helpers.dblTime (fun n => n ^ k)
    hp PEqualNP.Library.Helpers.dbl_time PEqualNP.Library.Helpers.dblTime_mono
    (fun a => by simp)
  simp only [List.length_replicate, Polynomial.eval_pow, Polynomial.eval_X] at h
  refine ⟨C + 10, PEqualNP.Library.Machines.time_mono h fun n => ?_⟩
  have e1 := hC n
  have e2 : n ^ k < 2 ^ (n ^ k) := Nat.lt_two_pow_self
  have e3 : (C + 10) * 2 ^ n ^ k = C * 2 ^ n ^ k + 10 * 2 ^ n ^ k := by ring
  simp only [PEqualNP.Library.Helpers.dblTime]
  rw [e3]
  generalize C * 2 ^ n ^ k = D
  generalize 2 ^ n ^ k = E at *
  generalize n ^ k = N at *
  omega
end


-- ==== PEqualNP.Library.Machines.SquareClock
section

/-!
# The quadratic clock

Helper module (proofs only, no statement may use it). The duplication machine and the unary
multiplication machine are repackaged with explicit time functions and composed, so that
`x ↦ replicate (x.length ^ 2) true` is computed within an explicit quadratic time.
-/

namespace PEqualNP.Library.Machines

open Turing

/-- Duplicating a string takes `4 * n + 4` steps. -/
theorem dup_time :
    PEqualNP.Library.ComputableInTime (fun x : List Bool => x) PEqualNP.Library.encodePair
      (fun x : List Bool => (x, x)) (fun n : ℕ => 4 * n + 4) := by
  let φ₁ : Bool → Option (Bool ⊕ Bool) := fun b => some (Sum.inl b)
  let φ₂ : Bool → Option (Bool ⊕ Bool) := fun b => some (Sum.inr b)
  let d : Option (Bool ⊕ Bool) := some (Sum.inl true)
  have hd : ∀ φ : Bool → Option (Bool ⊕ Bool), d = none → ∀ x, φ x = none :=
    fun φ h => by simp [d] at h
  have hid : ∀ x : List Bool, PEqualNP.Library.encodePair (x, x) =
      x.filterMap φ₁ ++ x.filterMap φ₂ := by
    intro x
    have h1 : x.filterMap φ₁ = x.map Sum.inl := by
      simp [φ₁]
    have h2 : x.filterMap φ₂ = x.map Sum.inr := by
      simp [φ₂]
    rw [h1, h2]; rfl
  exact ⟨{
    tm := tp φ₁ φ₂ d
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := fun n => 4 * n + 4
    outputsFun := fun a =>
      { steps := a.length + 1 + (a.length + 1) + (a.length + 1) + (a.length + 1)
        evals_in_steps := by
          have hm : ∀ (γ : Type) (l : List γ), List.map (Equiv.refl γ).invFun l = l :=
            fun γ l => by simp
          have := tp_run φ₁ φ₂ d (hd φ₁) (hd φ₂) a
          exact (congrArg (fun l => (flip bind (TM2.step (tpProg φ₁ φ₂ d)))^[a.length + 1 +
            (a.length + 1) + (a.length + 1) + (a.length + 1)]
            (some (initList (tp φ₁ φ₂ d) l))) (hm Bool a)).trans
            (this.trans (congrArg (fun l => some (haltList (tp φ₁ φ₂ d) l))
              ((hid a).symm.trans (hm _ (PEqualNP.Library.encodePair (a, a))).symm)))
        steps_le_m := by
          show _ ≤ 4 * a.length + 4
          omega } }, fun _ => le_rfl⟩

/-- Unary multiplication of the lengths of a pair takes at most `2 * m ^ 2 + 5 * m + 3` steps
on a pair of total length `m`. -/
theorem mul_time :
    PEqualNP.Library.ComputableInTime PEqualNP.Library.encodePair (fun x : List Bool => x)
      (fun p : List Bool × List Bool => List.replicate (p.1.length * p.2.length) true)
      (fun m : ℕ => 2 * m ^ 2 + 5 * m + 3) := by
  exact ⟨{
    tm := mulTM
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := fun m => 2 * m ^ 2 + 5 * m + 3
    outputsFun := fun p =>
      { steps := mulSteps p.1.length p.2.length
        evals_in_steps := by
          have hm : ∀ (γ : Type) (l : List γ), List.map (Equiv.refl γ).invFun l = l :=
            fun γ l => by simp
          have := mul_run p.1 p.2
          exact (congrArg (fun l => (flip bind (TM2.step mulProg))^[mulSteps p.1.length
            p.2.length] (some (initList mulTM l))) (hm _ (PEqualNP.Library.encodePair p))).trans
            (this.trans (congrArg (fun l => some (haltList mulTM l)) (hm Bool _).symm))
        steps_le_m := by
          simp only [PEqualNP.Library.encodePair, List.length_append, List.length_map, mulSteps]
          nlinarith [Nat.zero_le (p.1.length * p.1.length),
            Nat.zero_le (p.2.length * p.2.length), Nat.zero_le (p.1.length * p.2.length)] } },
    fun _ => le_rfl⟩

/-- The quadratic clock with an explicit constant. -/
theorem square_time :
    PEqualNP.Library.ComputableInTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun x : List Bool => List.replicate (x.length ^ 2) true)
      (fun n : ℕ => 27 * n ^ 2 + 27) := by
  have h := comp_time (fun x : List Bool => x) PEqualNP.Library.encodePair
    (fun x : List Bool => x) (fun x : List Bool => (x, x))
    (fun p : List Bool × List Bool => List.replicate (p.1.length * p.2.length) true)
    (fun n : ℕ => 4 * n + 4) (fun m : ℕ => 2 * m ^ 2 + 5 * m + 3) (fun n : ℕ => 2 * n)
    dup_time mul_time
    (fun a b hab => by
      have := Nat.pow_le_pow_left hab 2
      show 2 * a ^ 2 + 5 * a + 3 ≤ 2 * b ^ 2 + 5 * b + 3
      omega)
    (fun a => by simp [PEqualNP.Library.encodePair]; omega)
  have h' : PEqualNP.Library.ComputableInTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun x : List Bool => List.replicate (x.length ^ 2) true)
      (fun n : ℕ => 4 * n + 4 + (2 * (2 * n) + 2) + (2 * (2 * n) ^ 2 + 5 * (2 * n) + 3)) := by
    simpa only [sq] using h
  refine time_mono h' fun n => ?_
  nlinarith [Nat.zero_le (n * n), Nat.le_mul_self n]

end PEqualNP.Library.Machines
end


-- ==== PEqualNP.Library.Helpers.PadMap
section

/-!
# Linear-time transducers with an explicit time bound, and two small rewrites

Helper module (proofs only, no statement may use it).

* `fst2_time`: a function produced by a finite-state transducer (at most two output symbols per
  input symbol, at most one at the end) is computable within `2 * n + 3` steps. This is
  `fst2_polyTime` with the time bound kept explicit.
* `sepPair_time`: the pair `(a, x)`, in the pair encoding, goes to `a ++ false :: x`.
* `consTrue_time`: `y` goes to `true :: y`.
-/

namespace PEqualNP.Library.Helpers

open Turing PEqualNP.Library.Machines

/-- A transducer function is computable within `2 * n + 3` steps. -/
theorem fst2_time {α β αΓ βΓ Q : Type} [Fintype αΓ] [Fintype Q] (ea : α → List αΓ)
    (eb : β → List βΓ) (f : α → β) (δ : Q → αΓ → Q × Option βΓ × Option βΓ)
    (fin : Q → Option βΓ) (q₀ : Q) (h : ∀ a, eb (f a) = fstRun2 δ fin q₀ (ea a)) :
    PEqualNP.Library.ComputableInTime ea eb f (fun n => 2 * n + 3) := by
  classical
  let d : Option βΓ := if h : Nonempty βΓ then some (Classical.choice h) else none
  have hd : ∀ _ : βΓ, d ≠ none := by
    intro y
    have hn : Nonempty βΓ := ⟨y⟩
    simp [d, hn]
  exact ⟨{
    tm := trM δ fin q₀ d
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := fun n => 2 * n + 3
    outputsFun := fun a =>
      { steps := (ea a).length + 1 + 1 + ((ea a).length + 1)
        evals_in_steps := by
          have hm : ∀ (γ : Type) (l : List γ), List.map (Equiv.refl γ).invFun l = l :=
            fun γ l => by simp
          have := trM_run δ fin q₀ d hd (ea a)
          exact (congrArg (fun l => (flip bind (TM2.step (trProg δ fin q₀ d)))^[(ea a).length +
            1 + 1 + ((ea a).length + 1)] (some (initList (trM δ fin q₀ d) l)))
            (hm αΓ (ea a))).trans
            (this.trans (congrArg (fun l => some (haltList (trM δ fin q₀ d) l))
              ((h a).symm.trans (hm βΓ (eb (f a))).symm)))
        steps_le_m := by omega } }, fun _ => le_rfl⟩

/-- Transducer writing the separator at the first symbol of the second component. -/
def sepδ : Bool → (Bool ⊕ Bool) → Bool × Option Bool × Option Bool
  | false, Sum.inl b => (false, some b, none)
  | false, Sum.inr b => (true, some false, some b)
  | true, Sum.inl b => (true, some b, none)
  | true, Sum.inr b => (true, some b, none)

/-- End of input: write the separator if it was not written. -/
def sepFin : Bool → Option Bool
  | false => some false
  | true => none

theorem sep_run_true (x : List Bool) : fstRun2 sepδ sepFin true (x.map Sum.inr) = x := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [fstRun2, sepδ, ih]

theorem sep_run_false (a x : List Bool) :
    fstRun2 sepδ sepFin false (a.map Sum.inl ++ x.map Sum.inr) = a ++ false :: x := by
  induction a with
  | nil =>
    cases x with
    | nil => rfl
    | cons b x => simp [fstRun2, sepδ, sep_run_true]
  | cons b a ih => simp [fstRun2, sepδ, ih]

theorem sepPair_time : PEqualNP.Library.ComputableInTime PEqualNP.Library.encodePair
    (fun x : List Bool => x) (fun p : List Bool × List Bool => p.1 ++ false :: p.2)
    (fun n => 2 * n + 3) :=
  fst2_time _ _ _ sepδ sepFin false (fun p => (sep_run_false p.1 p.2).symm)

/-- Transducer writing one extra `true` in front. -/
def consδ : Bool → Bool → Bool × Option Bool × Option Bool
  | false, b => (true, some true, some b)
  | true, b => (true, some b, none)

/-- End of input: write the extra `true` if it was not written. -/
def consFin : Bool → Option Bool
  | false => some true
  | true => none

theorem cons_run_true (y : List Bool) : fstRun2 consδ consFin true y = y := by
  induction y with
  | nil => rfl
  | cons b y ih => simp [fstRun2, consδ, ih]

theorem cons_run_false (y : List Bool) : fstRun2 consδ consFin false y = true :: y := by
  cases y with
  | nil => rfl
  | cons b y => simp [fstRun2, consδ, cons_run_true]

theorem consTrue_time : PEqualNP.Library.ComputableInTime (fun x : List Bool => x)
    (fun x : List Bool => x) (fun y : List Bool => true :: y) (fun n => 2 * n + 3) :=
  fst2_time _ _ _ consδ consFin false (fun y => (cons_run_false y).symm)

end PEqualNP.Library.Helpers
end


-- ==== PEqualNP.Library.Evasion.Clock
section

/-!
# Evasion chain: the constant-factor unary scaling (T2a) and the exponential clock (CLK)

* `tp_time`: the two-pass machine with the explicit bound `4 * n + 4`.
* `lin_comp`: linear time composes with linear time when the intermediate output is linear.
* `scalePair`: `x ↦ (x, 1^(M * |x|))` in linear time, by `M` passes of the two-pass machine on
  the pair encoding, each pass appending `|x|` symbols to the second component.
* `t2a : StmtT2a`: `x ↦ 1^(a * |x| + b)` in linear time (project, then `b` times `true ::`).
* `clk : StmtCLK`: scale by `p`, the exponential clock L083 at `k = 1`, scale by `K` and add `K`.
-/

namespace PEqualNP.Library.Evasion

open Turing PEqualNP.Library.Machines

/-- The two-pass machine with an explicit time bound. -/
theorem tp_time {α β Γ₀ Γ₁ : Type} [Fintype Γ₀] (ea : α → List Γ₀) (eb : β → List Γ₁)
    (f : α → β) (φ₁ φ₂ : Γ₀ → Option Γ₁) (y : Γ₁)
    (h : ∀ a, eb (f a) = (ea a).filterMap φ₁ ++ (ea a).filterMap φ₂) :
    PEqualNP.Library.ComputableInTime ea eb f (fun n => 4 * n + 4) := by
  have hd : ∀ φ : Γ₀ → Option Γ₁, (some y : Option Γ₁) = none → ∀ x, φ x = none :=
    fun φ h => by simp at h
  exact ⟨{
    tm := tp φ₁ φ₂ (some y)
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := fun n => 4 * n + 4
    outputsFun := fun a =>
      { steps := (ea a).length + 1 + ((ea a).length + 1) + ((ea a).length + 1) +
          ((ea a).length + 1)
        evals_in_steps := by
          have hm : ∀ (γ : Type) (l : List γ), List.map (Equiv.refl γ).invFun l = l :=
            fun γ l => by simp
          have := tp_run φ₁ φ₂ (some y) (hd φ₁) (hd φ₂) (ea a)
          exact (congrArg (fun l => (flip bind (TM2.step (tpProg φ₁ φ₂ (some y))))^[(ea a).length
            + 1 + ((ea a).length + 1) + ((ea a).length + 1) + ((ea a).length + 1)]
            (some (initList (tp φ₁ φ₂ (some y)) l))) (hm Γ₀ (ea a))).trans
            (this.trans (congrArg (fun l => some (haltList (tp φ₁ φ₂ (some y)) l))
              ((h a).symm.trans (hm Γ₁ (eb (f a))).symm)))
        steps_le_m := by
          show _ ≤ 4 * (ea a).length + 4
          omega } }, fun _ => le_rfl⟩

/-- Linear time after linear time, with a linearly bounded intermediate output. -/
theorem lin_comp {α β γ αΓ βΓ γΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {ec : γ → List γΓ} {f : α → β} {g : β → γ} {C₁ C₂ D : ℕ}
    (h₁ : PEqualNP.Library.ComputableInTime ea eb f (fun n => C₁ * n + C₁))
    (h₂ : PEqualNP.Library.ComputableInTime eb ec g (fun n => C₂ * n + C₂))
    (hlen : ∀ a, (eb (f a)).length ≤ D * (ea a).length + D) :
    ∃ C : ℕ, PEqualNP.Library.ComputableInTime ea ec (fun a => g (f a)) (fun n => C * n + C) := by
  have h := comp_time ea eb ec f g _ _ (fun n => D * n + D) h₁ h₂
    (fun a b hab => by
      show C₂ * a + C₂ ≤ C₂ * b + C₂
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hab) _) hlen
  refine ⟨C₁ + 2 * D + 2 + C₂ * D + C₂, time_mono h fun n => ?_⟩
  show C₁ * n + C₁ + (2 * (D * n + D) + 2) + (C₂ * (D * n + D) + C₂) ≤
    (C₁ + 2 * D + 2 + C₂ * D + C₂) * n + (C₁ + 2 * D + 2 + C₂ * D + C₂)
  nlinarith [Nat.zero_le (C₂ * n), Nat.zero_le n]

theorem filterMap_const {Γ₀ Γ₁ : Type} (c : Γ₁) (l : List Γ₀) :
    l.filterMap (fun _ => some c) = List.replicate l.length c := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih, List.replicate_succ]

/-- Keep the first component. -/
def stφ₁ : Bool ⊕ Bool → Option (Bool ⊕ Bool)
  | Sum.inl b => some (Sum.inl b)
  | Sum.inr _ => none

/-- Second component of the pair encoding. -/
def prφ : Bool ⊕ Bool → Option Bool
  | Sum.inl _ => none
  | Sum.inr b => some b

theorem filterMap_stφ₁ (x y : List Bool) :
    (PEqualNP.Library.encodePair (x, y)).filterMap stφ₁ = x.map Sum.inl := by
  induction x with
  | nil =>
    simp only [PEqualNP.Library.encodePair, List.map_nil, List.nil_append]
    induction y with
    | nil => rfl
    | cons b y ih => simp [stφ₁]
  | cons b x ih => simpa [PEqualNP.Library.encodePair, stφ₁] using ih

theorem filterMap_prφ (x y : List Bool) :
    (PEqualNP.Library.encodePair (x, y)).filterMap prφ = y := by
  induction x with
  | nil =>
    simp only [PEqualNP.Library.encodePair, List.map_nil, List.nil_append]
    induction y with
    | nil => rfl
    | cons b y ih => simpa [prφ] using ih
  | cons b x ih => exact (List.filterMap_cons_none rfl).trans ih

/-- One pass: append `|x|` ones to the second component. -/
theorem step_time : PEqualNP.Library.ComputableInTime PEqualNP.Library.encodePair
    PEqualNP.Library.encodePair
    (fun q : List Bool × List Bool => (q.1, List.replicate (q.1.length + q.2.length) true))
    (fun n => 4 * n + 4) :=
  tp_time _ _ _ stφ₁ (fun _ => some (Sum.inr true)) (Sum.inl true) (fun q => by
    rw [filterMap_const, filterMap_stφ₁]
    simp [PEqualNP.Library.encodePair, List.map_replicate])

/-- The pair `(x, 1^(M * |x|))` in linear time. -/
theorem scalePair (M : ℕ) : ∃ C : ℕ, PEqualNP.Library.ComputableInTime (fun x : List Bool => x)
    PEqualNP.Library.encodePair (fun x : List Bool => (x, List.replicate (M * x.length) true))
    (fun n => C * n + C) := by
  induction M with
  | zero =>
    refine ⟨4, time_mono (tp_time _ _ _ (fun b => some (Sum.inl b)) (fun _ => none)
      (Sum.inl true) (fun x => ?_)) fun n => by omega⟩
    simp [PEqualNP.Library.encodePair]
  | succ M ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨C', hC'⟩ := lin_comp (D := M + 1) hC
      (time_mono step_time fun n => (by omega : 4 * n + 4 ≤ 4 * n + 4)) (fun x => by
        simp only [PEqualNP.Library.encodePair, List.length_append, List.length_map,
          List.length_replicate]
        nlinarith)
    refine ⟨C', ?_⟩
    have e : (fun x : List Bool => (x, List.replicate ((M + 1) * x.length) true)) =
        (fun x : List Bool => (x, List.replicate (x.length + (M * x.length)) true)) := by
      funext x; congr 2; ring
    rw [e]
    simpa only [List.length_replicate] using hC'

/-- T2a: `x ↦ 1^(a * |x| + b)` in linear time. -/
theorem t2a : StmtT2a := by
  intro a b
  induction b with
  | zero =>
    obtain ⟨C, hC⟩ := scalePair a
    have hp : PEqualNP.Library.ComputableInTime PEqualNP.Library.encodePair
        (fun x : List Bool => x) (fun q : List Bool × List Bool => q.2) (fun n => 4 * n + 4) :=
      tp_time _ _ _ prφ (fun _ => none) true (fun q => by
        rw [filterMap_prφ]; simp)
    obtain ⟨C', hC'⟩ := lin_comp (D := a + 1) hC hp (fun x => by
      simp only [PEqualNP.Library.encodePair, List.length_append, List.length_map,
        List.length_replicate]
      nlinarith)
    exact ⟨C', by simpa using hC'⟩
  | succ b ih =>
    obtain ⟨C, hC⟩ := ih
    have hc : PEqualNP.Library.ComputableInTime (fun x : List Bool => x)
        (fun x : List Bool => x) (fun y : List Bool => true :: y) (fun n => 3 * n + 3) :=
      time_mono PEqualNP.Library.Helpers.consTrue_time fun n => by omega
    obtain ⟨C', hC'⟩ := lin_comp (D := a + b) hC hc (fun x => by
      simp only [List.length_replicate]
      nlinarith)
    refine ⟨C', ?_⟩
    have e : (fun x : List Bool => List.replicate (a * x.length + (b + 1)) true) =
        (fun x : List Bool => true :: List.replicate (a * x.length + b) true) := by
      funext x; rw [← Nat.add_assoc, List.replicate_succ]
    rw [e]
    exact hC'

/-- CLK: the clock `m ↦ K * 2 ^ (p * m) + K` is constructible. -/
theorem clk : StmtCLK := by
  intro p K hp hK
  refine ⟨fun a b hab => ?_, fun n => ?_, ?_⟩
  · show K * 2 ^ (p * a) + K ≤ K * 2 ^ (p * b) + K
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.mul_le_mul_left p hab)
    exact Nat.add_le_add_right (Nat.mul_le_mul_left K this) K
  · show n ≤ K * 2 ^ (p * n) + K
    have h1 : n < 2 ^ n := Nat.lt_two_pow_self
    have h2 : 2 ^ n ≤ 2 ^ (p * n) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left n hp)
    have h3 : 2 ^ (p * n) ≤ K * 2 ^ (p * n) := Nat.le_mul_of_pos_left _ hK
    omega
  · obtain ⟨C₁, hC₁⟩ := t2a p 0
    obtain ⟨c, hc⟩ := PEqualNP.Library.L083 1 le_rfl
    obtain ⟨C₃, hC₃⟩ := t2a K K
    have h12 := comp_time (fun x : List Bool => x) (fun x : List Bool => x)
      (fun x : List Bool => x) _ _ _ _ (fun n => p * n + 0) hC₁ hc
      (fun a b hab => by
        show c * 2 ^ (a ^ 1) + c ≤ c * 2 ^ (b ^ 1) + c
        simp only [pow_one]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left c
          (Nat.pow_le_pow_right (by norm_num) hab)) c)
      (fun x => by simp)
    have h123 := comp_time (fun x : List Bool => x) (fun x : List Bool => x)
      (fun x : List Bool => x) _ _ _ _ (fun n => 2 ^ ((p * n + 0) ^ 1)) h12 hC₃
      (fun a b hab => by
        show C₃ * a + C₃ ≤ C₃ * b + C₃
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hab) _)
      (fun x => by simp)
    simp only [List.length_replicate, pow_one, Nat.add_zero] at h123
    refine ⟨C₁ + 2 * p + c + 2 + C₃ + C₁ + c + C₃ + 4, time_mono h123 fun n => ?_⟩
    have h1 : n < 2 ^ n := Nat.lt_two_pow_self
    have h2 : 2 ^ n ≤ 2 ^ (p * n) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left n hp)
    have h3 : 2 ^ (p * n) ≤ K * 2 ^ (p * n) := Nat.le_mul_of_pos_left _ hK
    show _ ≤ (C₁ + 2 * p + c + 2 + C₃ + C₁ + c + C₃ + 4) * (K * 2 ^ (p * n) + K) +
      (C₁ + 2 * p + c + 2 + C₃ + C₁ + c + C₃ + 4)
    generalize 2 ^ (p * n) = E at *
    generalize K * E = KE at *
    have hnE : n ≤ E := by omega
    nlinarith [Nat.mul_le_mul_left C₁ hnE, Nat.mul_le_mul_left p hnE,
      Nat.mul_le_mul_left (C₁ + 2 * p + c + 2 + C₃ + C₁ + c + C₃ + 4) h3]

end PEqualNP.Library.Evasion
end


-- ==== PEqualNP.TMC.Timed
section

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

private theorem fm_some_bm60 {α β γ : Type} (h : α → β) (φ : β → Option γ) (g : α → γ)
    (hφ : ∀ a, φ (h a) = some (g a)) (l : List α) : (l.map h).filterMap φ = l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [hφ, ih]

private theorem fm_none_bm60 {α β γ : Type} (h : α → β) (φ : β → Option γ)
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
  have h1 := fm_some_bm60 (fun b : Bool => b) (fun b : Bool => some (Sum.inl (β := Bool) b))
    Sum.inl (fun _ => rfl) (ea a)
  have h2 := fm_some_bm60 (fun b : Bool => b) (fun b : Bool => some (Sum.inr (α := Bool) b))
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
  rw [fm_none_bm60 Sum.inl _ (fun _ => rfl) (eb x),
    fm_some_bm60 Sum.inr _ Sum.inl (fun _ => rfl) (ed w),
    fm_some_bm60 Sum.inl _ Sum.inr (fun _ => rfl) (eb x),
    fm_none_bm60 Sum.inr _ (fun _ => rfl) (ed w)]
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
end


-- ==== PEqualNP.TMC.TimedNum
section

/-! # Timed number-valued machines

`TB ea eb f T L`: `f` is computed within the monotone time `T`, and its encoded output has length at
most the monotone `L` of the encoded input length. Combinators build bundles with explicit `T`, `L`,
so a final bound such as `(n+2)^(a(n+1)) (l+1)^a` (KANNAN-ILP, 2b49f8e69cde) can be checked by `mono`.
-/

namespace TMC.TimedNum
open TMC.Timed PEqualNP.Library PEqualNP.Library.Machines PEqualNP.CircuitLowerBounds

/-- A timed machine bundle. -/
structure TB {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (f : α → β) (T L : ℕ → ℕ) :
    Prop where
  run : ComputableInTime ea eb f T
  mT : Monotone T
  mL : Monotone L
  len : ∀ a, (eb (f a)).length ≤ L (ea a).length

/-- Weaken time and length bounds. -/
theorem TB.mono' {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    {T L T' L' : ℕ → ℕ} (h : TB ea eb f T L) (mT : Monotone T') (mL : Monotone L')
    (hT : ∀ n, T n ≤ T' n) (hL : ∀ n, L n ≤ L' n) : TB ea eb f T' L' :=
  ⟨mono h.run hT, mT, mL, fun a => (h.len a).trans (hL _)⟩

private theorem fm_some_bm61 {α β γ : Type} (h : α → β) (φ : β → Option γ) (g : α → γ)
    (hφ : ∀ a, φ (h a) = some (g a)) (l : List α) : (l.map h).filterMap φ = l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [hφ, ih]

/-- Typed concatenation of a pair in `4 n + 4` steps. -/
theorem appendT_time {β γ : Type} (eb : β → List Bool) (ec : γ → List Bool) :
    ComputableInTime (fun q : β × γ => encodePair (eb q.1, ec q.2))
      (fun q : β × γ => eb q.1 ++ ec q.2) (fun q => q) (fun n => 4 * n + 4) := by
  refine PEqualNP.Library.Evasion.tp_time _ _ _
    (fun s : Bool ⊕ Bool => Sum.elim (fun b => some b) (fun b => some b) s)
    (fun _ => none) true ?_
  rintro ⟨x, w⟩
  simp only [encodePair, List.filterMap_append]
  have hn : ∀ l : List (Bool ⊕ Bool), l.filterMap (fun _ => (none : Option Bool)) = [] := by
    intro l; induction l <;> simp_all
  rw [hn, hn, fm_some_bm61 Sum.inl _ (fun b => b) (fun _ => rfl) (eb x),
    fm_some_bm61 Sum.inr _ (fun b => b) (fun _ => rfl) (ec w)]
  simp

/-- The fan-out time bound, as a function. -/
def fanT (Tf Tg Lf Lg : ℕ → ℕ) (n : ℕ) : ℕ :=
  let B := 2 * n + Lf (2 * n) + Lg (2 * n + Lf (2 * n))
  Tf B + Tg B + 40 * B + 40

theorem fanT_mono {Tf Tg Lf Lg : ℕ → ℕ} (a : Monotone Tf) (b : Monotone Tg) (c : Monotone Lf)
    (d : Monotone Lg) : Monotone (fanT Tf Tg Lf Lg) := by
  intro x y h
  have h1 : Lf (2 * x) ≤ Lf (2 * y) := c (by omega)
  have h2 : Lg (2 * x + Lf (2 * x)) ≤ Lg (2 * y + Lf (2 * y)) := d (by omega)
  have h3 := a (show 2 * x + Lf (2 * x) + Lg (2 * x + Lf (2 * x)) ≤
    2 * y + Lf (2 * y) + Lg (2 * y + Lf (2 * y)) by omega)
  have h4 := b (show 2 * x + Lf (2 * x) + Lg (2 * x + Lf (2 * x)) ≤
    2 * y + Lf (2 * y) + Lg (2 * y + Lf (2 * y)) by omega)
  simp only [fanT]
  omega

/-- **Timed concatenated fan-out** `a ↦ eb (f a) ++ ec (g a)`. -/
theorem fanC {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : α → γ} {Tf Tg Lf Lg : ℕ → ℕ}
    (hf : TB ea eb f Tf Lf) (hg : TB ea ec g Tg Lg) :
    TB ea (fun q : β × γ => eb q.1 ++ ec q.2) (fun a => (f a, g a))
      (fun n => fanT Tf Tg Lf Lg n + 6 * (Lf n + Lg n) + 6) (fun n => Lf n + Lg n) := by
  have F := fan_time hf.mT hg.mT hf.mL hg.mL hf.len hg.len hf.run hg.run
  have mA : Monotone (fun n : ℕ => 4 * n + 4) := by intro a b h; simp only; omega
  have C := comp_time _ _ _ _ _ _ _ (fun n => Lf n + Lg n) F (appendT_time eb ec) mA
    (fun a => by simp only [len_pair]; have := hf.len a; have := hg.len a; omega)
  refine ⟨mono C (fun n => ?_), ?_, ?_, ?_⟩
  · simp only [fanT]; omega
  · intro x y h
    have := fanT_mono hf.mT hg.mT hf.mL hg.mL h
    have := hf.mL h; have := hg.mL h
    simp only; omega
  · intro x y h; have := hf.mL h; have := hg.mL h; simp only; omega
  · intro a; simp only [List.length_append]; have := hf.len a; have := hg.len a; omega

/-- Apply a timed machine after another. -/
theorem comp {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} {T1 L1 T2 L2 : ℕ → ℕ}
    (h1 : TB ea eb f T1 L1) (h2 : TB eb ec g T2 L2) :
    TB ea ec (fun a => g (f a)) (fun n => T1 n + (2 * L1 n + 2) + T2 (L1 n)) (fun n => L2 (L1 n)) := by
  refine ⟨comp_time _ _ _ _ _ _ _ L1 h1.run h2.run h2.mT h1.len, ?_, ?_, ?_⟩
  · intro x y h
    have := h1.mT h; have := h1.mL h; have := h2.mT (h1.mL h)
    simp only; omega
  · intro x y h; exact h2.mL (h1.mL h)
  · intro a; exact (h2.len (f a)).trans (h2.mL (h1.len a))

/-- **Binary operation on two number-valued machines**. -/
theorem bin {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {op : ℕ × ℕ → β}
    {f g : α → ℕ} {To Lo Tf Tg Lf Lg : ℕ → ℕ}
    (hop : TB NumKit.E2N eb op To Lo) (hf : TB ea encodeNat f Tf Lf) (hg : TB ea encodeNat g Tg Lg) :
    TB ea eb (fun a => op (f a, g a))
      (fun n => (fanT Tf Tg Lf Lg n + 6 * (Lf n + Lg n) + 6) + (2 * (Lf n + Lg n) + 2) +
        To (Lf n + Lg n)) (fun n => Lo (Lf n + Lg n)) :=
  comp (fanC hf hg) hop

theorem len_encodeNat (a : ℕ) : (encodeNat a).length = 2 * a.size + 1 := by
  simp [encodeNat, Nat.size_eq_bits_len]; ring

theorem size_add_le (a b : ℕ) : (a + b).size ≤ max a.size b.size + 1 := by
  rw [Nat.size_le]
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  have h1 : 2 ^ a.size ≤ 2 ^ max a.size b.size := Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
  have h2 : 2 ^ b.size ≤ 2 ^ max a.size b.size := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
  rw [pow_succ]; omega

theorem size_mul_le (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)

theorem size_sub_le (a b : ℕ) : (a - b).size ≤ a.size := Nat.size_le_size (Nat.sub_le a b)

theorem monoLin (c d : ℕ) : Monotone (fun n : ℕ => c * n + d) := by
  intro x y h; simp only; exact Nat.add_le_add_right (Nat.mul_le_mul_left c h) d

/-- Addition: `10 n + 30` steps, output at most `n + 2`. -/
theorem addTB : TB NumKit.E2N encodeNat (fun p : ℕ × ℕ => p.1 + p.2) (fun n => 10 * n + 30)
    (fun n => 1 * n + 2) :=
  ⟨TMC.Add.add_time, monoLin 10 30, monoLin 1 2, fun p => by
    simp only [NumKit.E2N, List.length_append, len_encodeNat]
    have := size_add_le p.1 p.2
    have := max_le_add_of_nonneg (Nat.zero_le p.1.size) (Nat.zero_le p.2.size)
    omega⟩

/-- Multiplication: `10 n^2 + 60 n + 70` steps, output at most `n`. -/
theorem mulTB : TB NumKit.E2N encodeNat (fun p : ℕ × ℕ => p.1 * p.2)
    (fun n => 10 * n ^ 2 + 60 * n + 70) (fun n => 1 * n + 0) :=
  ⟨TMC.Mul.mul_time, fun x y h => by have := Nat.pow_le_pow_left h 2; show 10 * x ^ 2 + 60 * x + 70 ≤ 10 * y ^ 2 + 60 * y + 70; omega,
    monoLin 1 0, fun p => by
    simp only [NumKit.E2N, List.length_append, len_encodeNat]
    have := size_mul_le p.1 p.2; omega⟩

/-- Truncated subtraction: `10 n + 40` steps, output at most `n`. -/
theorem subTB : TB NumKit.E2N encodeNat (fun p : ℕ × ℕ => p.1 - p.2) (fun n => 10 * n + 40)
    (fun n => 1 * n + 0) :=
  ⟨TMC.Sub.sub_time, monoLin 10 40, monoLin 1 0, fun p => by
    simp only [NumKit.E2N, List.length_append, len_encodeNat]
    have := size_sub_le p.1 p.2; omega⟩

/-- Comparisons: `10 n + 30` steps, one output symbol. -/
theorem ltTB : TB NumKit.E2N Computability.encodeBool (fun p : ℕ × ℕ => decide (p.1 < p.2))
    (fun n => 10 * n + 30) (fun n => 0 * n + 1) :=
  ⟨TMC.Cmp.lt_time, monoLin 10 30, monoLin 0 1, fun p => by simp [Computability.encodeBool]⟩

theorem leTB : TB NumKit.E2N Computability.encodeBool (fun p : ℕ × ℕ => decide (p.1 ≤ p.2))
    (fun n => 10 * n + 30) (fun n => 0 * n + 1) :=
  ⟨TMC.Cmp.le_time, monoLin 10 30, monoLin 0 1, fun p => by simp [Computability.encodeBool]⟩

theorem eqTB : TB NumKit.E2N Computability.encodeBool (fun p : ℕ × ℕ => decide (p.1 = p.2))
    (fun n => 10 * n + 30) (fun n => 0 * n + 1) :=
  ⟨TMC.Cmp.eq_time, monoLin 10 30, monoLin 0 1, fun p => by simp [Computability.encodeBool]⟩

end TMC.TimedNum
end


-- ==== PEqualNP.TMC.IntKit
section

/-! # Signed integers in the KANNAN-ILP encoding

The row 2b49f8e69cde writes an integer as
`I z = [decide (0 ≤ z)] ++ (z.natAbs.bits.flatMap fun d => [true, d]) ++ [false, false]`,
which is `decide (0 ≤ z) :: encodeNat z.natAbs ++ [false]`.

* `sgnSplit`: `I z ++ rest ↦ encodeNat b ++ encodeNat |z| ++ rest` (`b = 1` iff `0 ≤ z`), so the
  calculator machines act on sign and magnitude, in `4 n + 14` steps.
-/

namespace TMC.IntKit
open TMC Prog TMC.Add TMC.ZipNat TMC.Conv TMC.Pad PEqualNP.CircuitLowerBounds

/-- The row's integer encoding. -/
def I (z : ℤ) : List Bool :=
  [decide (0 ≤ z)] ++ (z.natAbs.bits.flatMap fun d => [true, d]) ++ [false, false]

theorem I_eq (z : ℤ) : I z = decide (0 ≤ z) :: (pairs z.natAbs.bits ++ false :: [false]) := by
  simp [I, pairs]

def sgnSplitP : BP 6 :=
  .seq (.blk (TMC.B.pushC 3 false (TMC.B.popA 0 (TMC.B.pushA 5 (TMC.B.clr .done)))))
  (.seq (movePairs 0 [3])
  (.seq (.blk (TMC.B.popA 0 (TMC.B.clr .done)))
  (.seq (moveTo 0 [4])
  (.seq (moveTo 4 [1])
  (.seq (.blk (TMC.B.pushC 1 false .done))
  (.seq (movePairs 3 [1])
  (.blk (TMC.B.popA 5 (.branch (fun v => v == some true)
    (TMC.B.pushC 1 false (TMC.B.pushC 1 true (TMC.B.pushC 1 true (TMC.B.clr .done))))
    (TMC.B.pushC 1 false (TMC.B.clr .done)))))))))))

/-- The sign as a number: `1` for `true`, `0` for `false`. -/
def bN (s : Bool) : ℕ := if s then 1 else 0

theorem enc_bN (s : Bool) : encodeNat (bN s) = (if s then [true, true, false] else [false]) := by
  cases s <;> simp [bN, encodeNat, Nat.bits, Nat.binaryRec]

theorem sgnSplitP_run (s : Bool) (M R : List Bool) :
    Run sgnSplitP (none, mk (s :: (pairs M ++ false :: false :: R)) [] [] [] [] [])
      (none, mk [] ((if s then [true, true, false] else [false]) ++ (pairs M ++ false :: R)) [] [] [] [])
      (4 * M.length + 4 * R.length + 14) := by
  have h1 := Run.blk (TMC.B.pushC 3 false (TMC.B.popA 0 (TMC.B.pushA 5 (TMC.B.clr .done))) : BB 6)
    (none, mk (s :: (pairs M ++ false :: false :: R)) [] [] [] [] [])
  have e1 : Blk.run (TMC.B.pushC 3 false (TMC.B.popA 0 (TMC.B.pushA 5 (TMC.B.clr .done))) : BB 6)
      (none, mk (s :: (pairs M ++ false :: false :: R)) [] [] [] [] []) =
      (none, mk (pairs M ++ false :: false :: R) [] [] [false] [] [s]) := by
    simp only [TMC.B.pushC, TMC.B.popA, TMC.B.pushA, TMC.B.clr, Blk.run]
    congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e1] at h1
  have h2 := movePairs_run (0 : Fin 6) [3] (by simp) (by simp) M (false :: R) none
    (mk (pairs M ++ false :: false :: R) [] [] [false] [] [s]) (by simp [mk])
  have e2 : (fun k => if k = (0 : Fin 6) then false :: R else if k ∈ [(3 : Fin 6)] then
      pairs M.reverse ++ mk (pairs M ++ false :: false :: R) [] [] [false] [] [s] k
      else mk (pairs M ++ false :: false :: R) [] [] [false] [] [s] k) =
      mk (false :: R) [] [] (pairs M.reverse ++ [false]) [] [s] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e2] at h2
  have h3 := Run.blk (TMC.B.popA 0 (TMC.B.clr .done) : BB 6)
    (none, mk (false :: R) [] [] (pairs M.reverse ++ [false]) [] [s])
  have e3 : Blk.run (TMC.B.popA 0 (TMC.B.clr .done) : BB 6)
      (none, mk (false :: R) [] [] (pairs M.reverse ++ [false]) [] [s]) =
      (none, mk R [] [] (pairs M.reverse ++ [false]) [] [s]) := by
    simp only [TMC.B.popA, TMC.B.clr, Blk.run]
    congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e3] at h3
  have h4 := moveTo_run (0 : Fin 6) [4] (by simp) (by simp) none
    (mk R [] [] (pairs M.reverse ++ [false]) [] [s])
  have e4 : moveToS (0 : Fin 6) [4] (mk R [] [] (pairs M.reverse ++ [false]) [] [s]) =
      mk [] [] [] (pairs M.reverse ++ [false]) R.reverse [s] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e4] at h4
  have h5 := moveTo_run (4 : Fin 6) [1] (by simp) (by simp) none
    (mk [] [] [] (pairs M.reverse ++ [false]) R.reverse [s])
  have e5 : moveToS (4 : Fin 6) [1] (mk [] [] [] (pairs M.reverse ++ [false]) R.reverse [s]) =
      mk [] R [] (pairs M.reverse ++ [false]) [] [s] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e5] at h5
  have h6 := Run.blk (TMC.B.pushC 1 false .done : BB 6)
    (none, mk [] R [] (pairs M.reverse ++ [false]) [] [s])
  have e6 : Blk.run (TMC.B.pushC 1 false .done : BB 6)
      (none, mk [] R [] (pairs M.reverse ++ [false]) [] [s]) =
      (none, mk [] (false :: R) [] (pairs M.reverse ++ [false]) [] [s]) := by
    simp only [TMC.B.pushC, Blk.run]
    congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e6] at h6
  have h7 := movePairs_run (3 : Fin 6) [1] (by simp) (by simp) M.reverse [] none
    (mk [] (false :: R) [] (pairs M.reverse ++ [false]) [] [s]) (by simp [mk])
  have e7 : (fun k => if k = (3 : Fin 6) then [] else if k ∈ [(1 : Fin 6)] then
      pairs M.reverse.reverse ++ mk [] (false :: R) [] (pairs M.reverse ++ [false]) [] [s] k
      else mk [] (false :: R) [] (pairs M.reverse ++ [false]) [] [s] k) =
      mk [] (pairs M ++ false :: R) [] [] [] [s] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e7] at h7
  have h8 := Run.blk (TMC.B.popA 5 (.branch (fun v => v == some true)
    (TMC.B.pushC 1 false (TMC.B.pushC 1 true (TMC.B.pushC 1 true (TMC.B.clr .done))))
    (TMC.B.pushC 1 false (TMC.B.clr .done))) : BB 6) (none, mk [] (pairs M ++ false :: R) [] [] [] [s])
  have e8 : Blk.run (TMC.B.popA 5 (.branch (fun v => v == some true)
      (TMC.B.pushC 1 false (TMC.B.pushC 1 true (TMC.B.pushC 1 true (TMC.B.clr .done))))
      (TMC.B.pushC 1 false (TMC.B.clr .done))) : BB 6) (none, mk [] (pairs M ++ false :: R) [] [] [] [s]) =
      (none, mk [] ((if s then [true, true, false] else [false]) ++ (pairs M ++ false :: R)) [] [] [] []) := by
    cases s
    all_goals
      simp only [TMC.B.pushC, TMC.B.popA, TMC.B.clr, Blk.run]
      first
      | rw [show (mk [] (pairs M ++ false :: R) [] [] [] [false] 5).head? = some false from rfl]
      | rw [show (mk [] (pairs M ++ false :: R) [] [] [] [true] 5).head? = some true from rfl]
      simp only [beq_self_eq_true, cond_true, cond_false, reduceCtorEq]
      simp
      funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e8] at h8
  have h := Run.seq h1 (Run.seq h2 (Run.seq h3 (Run.seq h4 (Run.seq h5 (Run.seq h6 (Run.seq h7 h8))))))
  convert h using 1
  · rfl
  · simp [mk]; omega

/-- **Sign split** with an explicit bound: `I z ++ rest ↦ encodeNat b ++ encodeNat |z| ++ rest`. -/
theorem sgnSplit_time : PEqualNP.Library.ComputableInTime
    (fun p : ℤ × List Bool => I p.1 ++ p.2)
    (fun q : ℕ × ℕ × List Bool => encodeNat q.1 ++ encodeNat q.2.1 ++ q.2.2)
    (fun p => (bN (decide (0 ≤ p.1)), p.1.natAbs, p.2)) (fun n => 4 * n + 14) := by
  refine computableInTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ sgnSplitP 0 1 none
    (Equiv.refl _) (Equiv.refl _) (fun n => 4 * n + 14) (fun p => ?_)
  simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1]
  have hr := sgnSplitP_run (decide (0 ≤ p.1)) p.1.natAbs.bits p.2
  refine ⟨4 * p.1.natAbs.bits.length + 4 * p.2.length + 14, ?_, ?_⟩
  · have : (pairs p.1.natAbs.bits).length = 2 * p.1.natAbs.bits.length := length_pairs _
    simp only [I_eq, List.length_append, List.length_cons, this]; omega
  · have e_in : I p.1 ++ p.2 = decide (0 ≤ p.1) :: (pairs p.1.natAbs.bits ++ false :: false :: p.2) := by
      simp [I_eq]
    have e_out : encodeNat (bN (decide (0 ≤ p.1))) ++ encodeNat p.1.natAbs ++ p.2 =
        (if decide (0 ≤ p.1) then [true, true, false] else [false]) ++
          (pairs p.1.natAbs.bits ++ false :: p.2) := by
      rw [enc_bN]; simp [encodeNat, pairs]
    rw [e_in, e_out]; exact hr

/-- First block of `sgnJoin`: read the sign `encodeNat (bN s)`, then record on stack 5 the output
sign `s || (magnitude = 0)` (the magnitude is zero iff its encoding starts with `false`). -/
def joinB0 : BB 6 :=
  TMC.B.pushC 3 false (TMC.B.popA 0 (.branch (fun v => v == some true)
    (TMC.B.popA 0 (TMC.B.popA 0 (TMC.B.pushC 5 true (TMC.B.clr .done))))
    (TMC.B.peekA 0 (.push 5 (fun v => v == some false) (TMC.B.clr .done)))))

def sgnJoinP : BP 6 :=
  .seq (.blk joinB0)
  (.seq (movePairs 0 [3])
  (.seq (moveTo 0 [4])
  (.seq (moveTo 4 [1])
  (.seq (.blk (TMC.B.pushC 1 false (TMC.B.pushC 1 false .done)))
  (.seq (movePairs 3 [1])
  (.blk (TMC.B.popA 5 (TMC.B.pushA 1 (TMC.B.clr .done)))))))))

theorem joinB0_run (s : Bool) (M R : List Bool) :
    Blk.run joinB0 (none, mk ((if s then [true, true, false] else [false]) ++ (pairs M ++ false :: R))
      [] [] [] [] []) = (none, mk (pairs M ++ false :: R) [] [] [false] [] [s || M.isEmpty]) := by
  cases s
  · cases M with
    | nil =>
      simp only [joinB0, TMC.B.pushC, TMC.B.popA, TMC.B.peekA, TMC.B.clr, Blk.run]
      simp [mk]; funext k; fin_cases k <;> simp [Function.update_apply]
    | cons b M =>
      simp only [joinB0, TMC.B.pushC, TMC.B.popA, TMC.B.peekA, TMC.B.clr, Blk.run]
      simp [mk, pairs]; funext k; fin_cases k <;> simp [Function.update_apply]
  · simp only [joinB0, TMC.B.pushC, TMC.B.popA, TMC.B.peekA, TMC.B.clr, Blk.run]
    simp [mk]; funext k; fin_cases k <;> simp [Function.update_apply]

theorem sgnJoinP_run (s : Bool) (M R : List Bool) :
    Run sgnJoinP (none, mk ((if s then [true, true, false] else [false]) ++ (pairs M ++ false :: R))
      [] [] [] [] [])
      (none, mk [] ((s || M.isEmpty) :: (pairs M ++ false :: false :: R)) [] [] [] [])
      (4 * M.length + 4 * R.length + 13) := by
  have h1 := Run.blk joinB0 (none, mk ((if s then [true, true, false] else [false]) ++
    (pairs M ++ false :: R)) [] [] [] [] [])
  rw [joinB0_run] at h1
  have h2 := movePairs_run (0 : Fin 6) [3] (by simp) (by simp) M R none
    (mk (pairs M ++ false :: R) [] [] [false] [] [s || M.isEmpty]) (by simp [mk])
  have e2 : (fun k => if k = (0 : Fin 6) then R else if k ∈ [(3 : Fin 6)] then
      pairs M.reverse ++ mk (pairs M ++ false :: R) [] [] [false] [] [s || M.isEmpty] k
      else mk (pairs M ++ false :: R) [] [] [false] [] [s || M.isEmpty] k) =
      mk R [] [] (pairs M.reverse ++ [false]) [] [s || M.isEmpty] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e2] at h2
  have h3 := moveTo_run (0 : Fin 6) [4] (by simp) (by simp) none
    (mk R [] [] (pairs M.reverse ++ [false]) [] [s || M.isEmpty])
  have e3 : moveToS (0 : Fin 6) [4] (mk R [] [] (pairs M.reverse ++ [false]) [] [s || M.isEmpty]) =
      mk [] [] [] (pairs M.reverse ++ [false]) R.reverse [s || M.isEmpty] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e3] at h3
  have h4 := moveTo_run (4 : Fin 6) [1] (by simp) (by simp) none
    (mk [] [] [] (pairs M.reverse ++ [false]) R.reverse [s || M.isEmpty])
  have e4 : moveToS (4 : Fin 6) [1] (mk [] [] [] (pairs M.reverse ++ [false]) R.reverse [s || M.isEmpty]) =
      mk [] R [] (pairs M.reverse ++ [false]) [] [s || M.isEmpty] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e4] at h4
  have h5 := Run.blk (TMC.B.pushC 1 false (TMC.B.pushC 1 false .done) : BB 6)
    (none, mk [] R [] (pairs M.reverse ++ [false]) [] [s || M.isEmpty])
  have e5 : Blk.run (TMC.B.pushC 1 false (TMC.B.pushC 1 false .done) : BB 6)
      (none, mk [] R [] (pairs M.reverse ++ [false]) [] [s || M.isEmpty]) =
      (none, mk [] (false :: false :: R) [] (pairs M.reverse ++ [false]) [] [s || M.isEmpty]) := by
    simp only [TMC.B.pushC, Blk.run]
    congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e5] at h5
  have h6 := movePairs_run (3 : Fin 6) [1] (by simp) (by simp) M.reverse [] none
    (mk [] (false :: false :: R) [] (pairs M.reverse ++ [false]) [] [s || M.isEmpty]) (by simp [mk])
  have e6 : (fun k => if k = (3 : Fin 6) then [] else if k ∈ [(1 : Fin 6)] then
      pairs M.reverse.reverse ++ mk [] (false :: false :: R) [] (pairs M.reverse ++ [false]) [] [s || M.isEmpty] k
      else mk [] (false :: false :: R) [] (pairs M.reverse ++ [false]) [] [s || M.isEmpty] k) =
      mk [] (pairs M ++ false :: false :: R) [] [] [] [s || M.isEmpty] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e6] at h6
  have h7 := Run.blk (TMC.B.popA 5 (TMC.B.pushA 1 (TMC.B.clr .done)) : BB 6)
    (none, mk [] (pairs M ++ false :: false :: R) [] [] [] [s || M.isEmpty])
  have e7 : Blk.run (TMC.B.popA 5 (TMC.B.pushA 1 (TMC.B.clr .done)) : BB 6)
      (none, mk [] (pairs M ++ false :: false :: R) [] [] [] [s || M.isEmpty]) =
      (none, mk [] ((s || M.isEmpty) :: (pairs M ++ false :: false :: R)) [] [] [] []) := by
    simp only [TMC.B.popA, TMC.B.pushA, TMC.B.clr, Blk.run]
    rw [show (mk [] (pairs M ++ false :: false :: R) [] [] [] [s || M.isEmpty] 5).head? =
      some (s || M.isEmpty) from rfl]
    congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e7] at h7
  have h := Run.seq h1 (Run.seq h2 (Run.seq h3 (Run.seq h4 (Run.seq h5 (Run.seq h6 h7)))))
  convert h using 1
  · rfl
  · simp [mk]; omega

/-- The signed integer with sign `s` (`true` = nonnegative) and magnitude `m`. -/
def sgn (s : Bool) (m : ℕ) : ℤ := if s then (m : ℤ) else -(m : ℤ)

theorem natAbs_sgn (s : Bool) (m : ℕ) : (sgn s m).natAbs = m := by
  cases s <;> simp [sgn]

theorem bits_isEmpty (m : ℕ) : m.bits.isEmpty = decide (m = 0) := by
  have h := Nat.size_eq_bits_len m
  by_cases hm : m = 0
  · subst hm; simp
  · have : m.size ≠ 0 := fun h0 => hm (Nat.size_eq_zero.1 h0)
    have hl : m.bits ≠ [] := fun hc => this (by rw [← h, hc]; rfl)
    simp [hm, List.isEmpty_iff, hl]

theorem dec_sgn (s : Bool) (m : ℕ) : decide (0 ≤ sgn s m) = (s || m.bits.isEmpty) := by
  rw [bits_isEmpty]
  cases s
  · by_cases hm : m = 0
    · subst hm; simp [sgn]
    · simp [sgn, hm]
  · simp [sgn]

/-- **Sign join** with an explicit bound: `encodeNat (bN s) ++ encodeNat m ++ rest ↦ I (±m) ++ rest`. -/
theorem sgnJoin_time : PEqualNP.Library.ComputableInTime
    (fun q : Bool × ℕ × List Bool => encodeNat (bN q.1) ++ encodeNat q.2.1 ++ q.2.2)
    (fun p : ℤ × List Bool => I p.1 ++ p.2)
    (fun q => (sgn q.1 q.2.1, q.2.2)) (fun n => 4 * n + 14) := by
  refine computableInTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ sgnJoinP 0 1 none
    (Equiv.refl _) (Equiv.refl _) (fun n => 4 * n + 14) (fun q => ?_)
  simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1]
  have hr := sgnJoinP_run q.1 q.2.1.bits q.2.2
  refine ⟨4 * q.2.1.bits.length + 4 * q.2.2.length + 13, ?_, ?_⟩
  · have : (pairs q.2.1.bits).length = 2 * q.2.1.bits.length := length_pairs _
    rw [enc_bN]; simp only [encodeNat, List.length_append, List.length_cons, this]
    split <;> simp <;> omega
  · have e_in : encodeNat (bN q.1) ++ encodeNat q.2.1 ++ q.2.2 =
        (if q.1 then [true, true, false] else [false]) ++ (pairs q.2.1.bits ++ false :: q.2.2) := by
      rw [enc_bN]; simp [encodeNat, pairs]
    have e_out : I (sgn q.1 q.2.1) ++ q.2.2 =
        (q.1 || q.2.1.bits.isEmpty) :: (pairs q.2.1.bits ++ false :: false :: q.2.2) := by
      rw [I_eq, natAbs_sgn, dec_sgn]; simp
    rw [e_in, e_out]; exact hr

end TMC.IntKit
end


-- ==== PEqualNP.TMC.PolyB
section

/-! # Degree-tracked machines

`PB ea eb f d`: for some constant `c`, `f` runs within `c (n+1)^d` steps and its output has length at
most `c (n+1)` (linear output). Composition, concatenated fan-out and binary operations keep the
degree `d` (for `1 ≤ d`); only the constant grows. This is the shape a row such as KANNAN-ILP
(2b49f8e69cde) asks for: a degree uniform in the dimension, a constant that may depend on it.
-/

namespace TMC.PolyB
open TMC.Timed TMC.TimedNum PEqualNP.Library PEqualNP.CircuitLowerBounds

def PB {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (f : α → β) (d : ℕ) : Prop :=
  ∃ c T L, TB ea eb f T L ∧ ∀ n, T n ≤ c * (n + 1) ^ d ∧ L n ≤ c * (n + 1)

theorem lin_pow (a b n d : ℕ) : (a * (n + 1) + b) ^ d ≤ (a + b) ^ d * (n + 1) ^ d := by
  rw [← mul_pow]; apply Nat.pow_le_pow_left; nlinarith

theorem le_pow (n d : ℕ) (hd : 1 ≤ d) : n + 1 ≤ (n + 1) ^ d := by
  calc n + 1 = (n + 1) ^ 1 := (pow_one _).symm
    _ ≤ (n + 1) ^ d := Nat.pow_le_pow_right (by omega) hd

theorem PB.of {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β} {d c : ℕ}
    {T L : ℕ → ℕ} (h : TB ea eb f T L) (hT : ∀ n, T n ≤ c * (n + 1) ^ d)
    (hL : ∀ n, L n ≤ c * (n + 1)) : PB ea eb f d := ⟨c, T, L, h, fun n => ⟨hT n, hL n⟩⟩

theorem PB.retype {α α' β β' : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β} {d : ℕ}
    (ea' : α' → List Bool) (eb' : β' → List Bool) (f' : α' → β') (φ : α' → α)
    (hin : ∀ x, ea' x = ea (φ x)) (hout : ∀ x, eb' (f' x) = eb (f (φ x)))
    (h : PB ea eb f d) : PB ea' eb' f' d := by
  obtain ⟨c, T, L, ⟨⟨m, hm⟩, mT, mL, hl⟩, hb⟩ := h
  refine ⟨c, T, L, ⟨⟨⟨m.toTM2ComputableAux, m.time, fun x => ?_⟩, hm⟩, mT, mL, ?_⟩, hb⟩
  · rw [hin, hout]; exact m.outputsFun (φ x)
  · intro x; rw [hin, hout]; exact hl (φ x)

theorem PB.comp {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} {d : ℕ} (hd : 1 ≤ d)
    (h1 : PB ea eb f d) (h2 : PB eb ec g d) : PB ea ec (fun a => g (f a)) d := by
  obtain ⟨c1, T1, L1, t1, b1⟩ := h1
  obtain ⟨c2, T2, L2, t2, b2⟩ := h2
  refine PB.of (TimedNum.comp t1 t2) (c := c1 + 2 * c1 + 2 + c2 * (c1 + 1) ^ d + c2 * (c1 + 1))
    (fun n => ?_) (fun n => ?_)
  · have e1 := (b1 n).1; have e2 := (b1 n).2
    have e3 := (b2 (L1 n)).1
    have e4 : (L1 n + 1) ^ d ≤ (c1 + 1) ^ d * (n + 1) ^ d :=
      (Nat.pow_le_pow_left (by omega) d).trans (lin_pow c1 1 n d)
    have e5 := le_pow n d hd
    have e6 : c2 * (L1 n + 1) ^ d ≤ c2 * (c1 + 1) ^ d * (n + 1) ^ d := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ e4
    have e7 : 2 * L1 n + 2 ≤ (2 * c1 + 2) * (n + 1) ^ d := by nlinarith
    nlinarith
  · have e2 := (b1 n).2
    have e3 := (b2 (L1 n)).2
    have e4 : c2 * (L1 n + 1) ≤ c2 * (c1 + 1) * (n + 1) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ (by nlinarith)
    have e5 : c2 * (c1 + 1) * (n + 1) ≤
        (c1 + 2 * c1 + 2 + c2 * (c1 + 1) ^ d + c2 * (c1 + 1)) * (n + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega

theorem PB.fanC {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : α → γ} {d : ℕ} (hd : 1 ≤ d)
    (hf : PB ea eb f d) (hg : PB ea ec g d) :
    PB ea (fun q : β × γ => eb q.1 ++ ec q.2) (fun a => (f a, g a)) d := by
  obtain ⟨cf, Tf, Lf, tf, bf⟩ := hf
  obtain ⟨cg, Tg, Lg, tg, bg⟩ := hg
  let K := 2 + 2 * cf + cg * (3 + 2 * cf)
  refine PB.of (TimedNum.fanC tf tg)
    (c := cf * (K + 1) ^ d + cg * (K + 1) ^ d + 40 * (K + 1) + 6 * (cf + cg) + 6 + cf + cg)
    (fun n => ?_) (fun n => ?_)
  · -- bound the intermediate size B
    have l1 : Lf (2 * n) ≤ 2 * cf * (n + 1) := by have := (bf (2 * n)).2; nlinarith
    have l2 : Lg (2 * n + Lf (2 * n)) ≤ cg * (3 + 2 * cf) * (n + 1) := by
      have := (bg (2 * n + Lf (2 * n))).2
      have : cg * (2 * n + Lf (2 * n) + 1) ≤ cg * ((3 + 2 * cf) * (n + 1)) :=
        Nat.mul_le_mul_left _ (by nlinarith)
      nlinarith
    set B := 2 * n + Lf (2 * n) + Lg (2 * n + Lf (2 * n)) with hB
    have hB1 : B + 1 ≤ (K + 1) * (n + 1) := by simp only [K]; nlinarith
    have pB : (B + 1) ^ d ≤ (K + 1) ^ d * (n + 1) ^ d := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left hB1 d
    have tf1 : Tf B ≤ cf * (K + 1) ^ d * (n + 1) ^ d := by
      have := (bf B).1; rw [mul_assoc]; exact this.trans (Nat.mul_le_mul_left _ pB)
    have tg1 : Tg B ≤ cg * (K + 1) ^ d * (n + 1) ^ d := by
      have := (bg B).1; rw [mul_assoc]; exact this.trans (Nat.mul_le_mul_left _ pB)
    have e5 := le_pow n d hd
    have lf1 := (bf n).2
    have lg1 := (bg n).2
    have hlin : 40 * B + 40 + 6 * (Lf n + Lg n) + 6 ≤
        (40 * (K + 1) + 6 * (cf + cg) + 6) * (n + 1) := by nlinarith
    have hlin2 : (40 * (K + 1) + 6 * (cf + cg) + 6) * (n + 1) ≤
        (40 * (K + 1) + 6 * (cf + cg) + 6) * (n + 1) ^ d := Nat.mul_le_mul_left _ e5
    simp only [fanT]
    nlinarith
  · have h1 := (bf n).2; have h2 := (bg n).2
    have : (cf + cg) * (n + 1) ≤ (cf * (K + 1) ^ d + cg * (K + 1) ^ d + 40 * (K + 1) +
        6 * (cf + cg) + 6 + cf + cg) * (n + 1) := Nat.mul_le_mul_right _ (by omega)
    nlinarith

theorem PB.bin {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {op : ℕ × ℕ → β}
    {f g : α → ℕ} {d : ℕ} (hd : 1 ≤ d)
    (hop : PB NumKit.E2N eb op d) (hf : PB ea encodeNat f d) (hg : PB ea encodeNat g d) :
    PB ea eb (fun a => op (f a, g a)) d :=
  PB.comp hd (PB.fanC hd hf hg) hop

/-- A linear-time bundle has every degree `d ≥ 1`. -/
theorem PB.lin {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β} {d a b e g : ℕ}
    (hd : 1 ≤ d) (h : TB ea eb f (fun n => a * n + b) (fun n => e * n + g)) : PB ea eb f d := by
  refine PB.of h (c := a + b + e + g) (fun n => ?_) (fun n => ?_)
  · have := le_pow n d hd
    have : a * n + b ≤ (a + b + e + g) * (n + 1) := by nlinarith
    nlinarith
  · nlinarith

/-- A quadratic-time bundle with linear output has every degree `d ≥ 2`. -/
theorem PB.quad {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    {d a b c e g : ℕ} (hd : 2 ≤ d)
    (h : TB ea eb f (fun n => a * n ^ 2 + b * n + c) (fun n => e * n + g)) : PB ea eb f d := by
  refine PB.of h (c := a + b + c + e + g) (fun n => ?_) (fun n => ?_)
  · have h2 : (n + 1) ^ 2 ≤ (n + 1) ^ d := Nat.pow_le_pow_right (by omega) hd
    have : a * n ^ 2 + b * n + c ≤ (a + b + c + e + g) * (n + 1) ^ 2 := by nlinarith
    nlinarith
  · nlinarith

theorem addPB {d : ℕ} (hd : 1 ≤ d) : PB NumKit.E2N encodeNat (fun p : ℕ × ℕ => p.1 + p.2) d :=
  PB.lin hd addTB
theorem subPB {d : ℕ} (hd : 1 ≤ d) : PB NumKit.E2N encodeNat (fun p : ℕ × ℕ => p.1 - p.2) d :=
  PB.lin hd subTB
theorem mulPB {d : ℕ} (hd : 2 ≤ d) : PB NumKit.E2N encodeNat (fun p : ℕ × ℕ => p.1 * p.2) d :=
  PB.quad hd mulTB
theorem ltPB {d : ℕ} (hd : 1 ≤ d) :
    PB NumKit.E2N Computability.encodeBool (fun p : ℕ × ℕ => decide (p.1 < p.2)) d := PB.lin hd ltTB
theorem lePB {d : ℕ} (hd : 1 ≤ d) :
    PB NumKit.E2N Computability.encodeBool (fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) d := PB.lin hd leTB
theorem eqPB {d : ℕ} (hd : 1 ≤ d) :
    PB NumKit.E2N Computability.encodeBool (fun p : ℕ × ℕ => decide (p.1 = p.2)) d := PB.lin hd eqTB

end TMC.PolyB
end


-- ==== PEqualNP.TMC.Signed
section

/-! # Timed bundles for signed arithmetic in the KANNAN encoding

Building blocks as `TimedNum.TB` bundles (explicit time and output length):
`fstTB` (`encodeNat a ++ rest ↦ encodeNat a`), `dropTB`, `splitTB`, `joinTB`, `eraseTB`, `constTB`,
and `TB.retype` (same machine, new typed view).
-/

namespace TMC.Signed
open TMC Prog TMC.Add TMC.Pad TMC.TimedNum TMC.IntKit TMC.Fst PEqualNP.CircuitLowerBounds
open PEqualNP.Library TMC.PolyB

/-- Same machine, new typed view. -/
theorem TB.retype {α α' β β' : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    {T L : ℕ → ℕ} (ea' : α' → List Bool) (eb' : β' → List Bool) (f' : α' → β') (φ : α' → α)
    (hin : ∀ x, ea' x = ea (φ x)) (hout : ∀ x, eb' (f' x) = eb (f (φ x)))
    (h : TB ea eb f T L) : TB ea' eb' f' T L := by
  obtain ⟨⟨c, hc⟩, mT, mL, hl⟩ := h
  refine ⟨⟨⟨c.toTM2ComputableAux, c.time, fun x => ?_⟩, hc⟩, mT, mL, ?_⟩
  · rw [hin, hout]; exact c.outputsFun (φ x)
  · intro x; rw [hin, hout]; exact hl (φ x)

theorem monoL (c d : ℕ) : Monotone (fun n : ℕ => c * n + d) := monoLin c d

/-- First number of a calculator stack, in `2 n + 10` steps. -/
theorem fstTB : TB (fun p : ℕ × List Bool => encodeNat p.1 ++ p.2) encodeNat (fun p => p.1)
    (fun n => 2 * n + 10) (fun n => 1 * n + 0) := by
  refine ⟨?_, monoL 2 10, monoL 1 0, fun p => by simp⟩
  refine computableInTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ fstP 0 1 none
    (Equiv.refl _) (Equiv.refl _) (fun n => 2 * n + 10) (fun p => ?_)
  simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1]
  have e1 : encodeNat p.1 ++ p.2 = pairs p.1.bits ++ false :: p.2 := by simp [encodeNat, pairs]
  have e2 : encodeNat p.1 = pairs p.1.bits ++ [false] := by simp [encodeNat, pairs]
  rw [e1, e2]
  refine ⟨_, ?_, fstP_run p.1.bits p.2⟩
  have : (pairs p.1.bits).length = 2 * p.1.bits.length := length_pairs _
  simp [this]; omega

/-- Drop the first number, in `10 n + 20` steps. -/
theorem dropTB : TB (fun p : ℕ × List Bool => encodeNat p.1 ++ p.2) (fun r : List Bool => r)
    (fun p => p.2) (fun n => 10 * n + 20) (fun n => 1 * n + 0) :=
  ⟨TMC.Stack.dropR_time, monoL 10 20, monoL 1 0, fun p => by simp⟩

/-- Sign split as a bundle. -/
theorem splitTB : TB (fun p : ℤ × List Bool => I p.1 ++ p.2)
    (fun q : ℕ × ℕ × List Bool => encodeNat q.1 ++ encodeNat q.2.1 ++ q.2.2)
    (fun p => (bN (decide (0 ≤ p.1)), p.1.natAbs, p.2)) (fun n => 4 * n + 14) (fun n => 1 * n + 2) := by
  refine ⟨sgnSplit_time, monoL 4 14, monoL 1 2, fun p => ?_⟩
  rw [enc_bN]
  have : (pairs p.1.natAbs.bits).length = 2 * p.1.natAbs.bits.length := length_pairs _
  simp only [I_eq, encodeNat, List.length_append, List.length_cons, this]
  split <;> simp <;> omega

/-- Sign join as a bundle. -/
theorem joinTB : TB (fun q : Bool × ℕ × List Bool => encodeNat (bN q.1) ++ encodeNat q.2.1 ++ q.2.2)
    (fun p : ℤ × List Bool => I p.1 ++ p.2) (fun q => (sgn q.1 q.2.1, q.2.2))
    (fun n => 4 * n + 14) (fun n => 1 * n + 2) := by
  refine ⟨sgnJoin_time, monoL 4 14, monoL 1 2, fun q => ?_⟩
  rw [enc_bN]
  have : (pairs q.2.1.bits).length = 2 * q.2.1.bits.length := length_pairs _
  simp only [I_eq, natAbs_sgn, encodeNat, List.length_append, List.length_cons, this]
  split <;> simp <;> omega

/-- Erase the input, in `4 n + 4` steps. -/
theorem eraseTB {α : Type} (ea : α → List Bool) :
    TB ea (fun r : List Bool => r) (fun _ => []) (fun n => 4 * n + 4) (fun n => 0 * n + 0) := by
  refine ⟨PEqualNP.Library.Evasion.tp_time _ _ _ (fun _ => none) (fun _ => none) true ?_,
    monoL 4 4, monoL 0 0, fun _ => by simp⟩
  intro a
  have hn : ∀ l : List Bool, l.filterMap (fun _ => (none : Option Bool)) = [] := by
    intro l; induction l <;> simp_all
  simp [hn]

/-- Push a constant onto a calculator stack. -/
theorem pushTB (k : ℕ) : TB (fun r : List Bool => r) (fun q : ℕ × List Bool => encodeNat q.1 ++ q.2)
    (fun r => (k, r)) (fun n => 10 * n + 10) (fun n => 1 * n + (encodeNat k).length) :=
  ⟨TMC.Stack.pushR_time k, monoL 10 10, monoL 1 _, fun r => by simp; omega⟩

/-- A constant, on any input. -/
theorem constTB {α : Type} (ea : α → List Bool) (k : ℕ) :
    TB ea encodeNat (fun _ => k)
      (fun n => (4 * n + 4) + (2 * (0 * n + 0) + 2) + (10 * (0 * n + 0) + 10))
      (fun n => 1 * (0 * n + 0) + (encodeNat k).length) :=
  TB.retype ea encodeNat (fun _ => k) id (fun _ => rfl) (fun _ => by simp)
    (comp (eraseTB ea) (pushTB k))

/-! ## Degree-tracked versions (every degree `d ≥ 1`) -/

section
variable {d : ℕ} (hd : 1 ≤ d)
include hd

theorem fstPB : PB (fun p : ℕ × List Bool => encodeNat p.1 ++ p.2) encodeNat (fun p => p.1) d :=
  PB.lin hd fstTB
theorem dropPB : PB (fun p : ℕ × List Bool => encodeNat p.1 ++ p.2) (fun r : List Bool => r)
    (fun p => p.2) d := PB.lin hd dropTB
theorem splitPB : PB (fun p : ℤ × List Bool => I p.1 ++ p.2)
    (fun q : ℕ × ℕ × List Bool => encodeNat q.1 ++ encodeNat q.2.1 ++ q.2.2)
    (fun p => (bN (decide (0 ≤ p.1)), p.1.natAbs, p.2)) d := PB.lin hd splitTB
theorem joinPB : PB (fun q : Bool × ℕ × List Bool => encodeNat (bN q.1) ++ encodeNat q.2.1 ++ q.2.2)
    (fun p : ℤ × List Bool => I p.1 ++ p.2) (fun q => (sgn q.1 q.2.1, q.2.2)) d := PB.lin hd joinTB

theorem constPB {α : Type} (ea : α → List Bool) (k : ℕ) : PB ea encodeNat (fun _ => k) d := by
  refine PB.of (constTB ea k) (c := 16 + (encodeNat k).length) (fun n => ?_) (fun n => ?_)
  · have := le_pow n d hd; nlinarith
  · nlinarith

/-! ### Projections from a calculator stack `encodeNat a ++ encodeNat b ++ rest` -/

abbrev E3 : ℕ × ℕ × List Bool → List Bool := fun q => encodeNat q.1 ++ encodeNat q.2.1 ++ q.2.2

theorem p1PB : PB E3 encodeNat (fun q => q.1) d :=
  PB.retype E3 encodeNat (fun q => q.1) (fun q => (q.1, encodeNat q.2.1 ++ q.2.2))
    (fun q => by simp [E3]) (fun _ => rfl) (fstPB hd)

theorem tailPB : PB E3 (fun p : ℕ × List Bool => encodeNat p.1 ++ p.2) (fun q => q.2) d :=
  PB.retype E3 _ (fun q => q.2) (fun q => (q.1, encodeNat q.2.1 ++ q.2.2))
    (fun q => by simp [E3]) (fun _ => rfl) (dropPB hd)

theorem p2PB : PB E3 encodeNat (fun q => q.2.1) d := PB.comp hd (tailPB hd) (fstPB hd)
theorem p3PB : PB E3 (fun r : List Bool => r) (fun q => q.2.2) d := PB.comp hd (tailPB hd) (dropPB hd)

/-! ### Two signed integers `I z₁ ++ I z₂` -/

abbrev E2I : ℤ × ℤ → List Bool := fun p => I p.1 ++ I p.2

theorem s1PB : PB E2I E3 (fun p => (bN (decide (0 ≤ p.1)), p.1.natAbs, I p.2)) d :=
  PB.retype E2I E3 _ (fun p => (p.1, I p.2)) (fun _ => rfl) (fun _ => rfl) (splitPB hd)

theorem s2PB : PB E2I E3 (fun p => (bN (decide (0 ≤ p.2)), p.2.natAbs, ([] : List Bool))) d := by
  have r : PB E2I (fun q : ℤ × List Bool => I q.1 ++ q.2) (fun p => (p.2, ([] : List Bool))) d :=
    PB.retype E2I _ (fun p => (p.2, ([] : List Bool))) id (fun _ => rfl) (fun _ => by simp)
      (PB.comp hd (s1PB hd) (p3PB hd))
  exact PB.comp hd r (splitPB hd)

/-- The four numbers `bN s₁, |z₁|, bN s₂, |z₂|` as machines on `I z₁ ++ I z₂`. -/
theorem b1PB : PB E2I encodeNat (fun p : ℤ × ℤ => bN (decide (0 ≤ p.1))) d :=
  PB.comp (f := fun p : ℤ × ℤ => (bN (decide (0 ≤ p.1)), p.1.natAbs, I p.2)) (g := fun q => q.1)
    hd (s1PB hd) (p1PB hd)
theorem m1PB : PB E2I encodeNat (fun p : ℤ × ℤ => p.1.natAbs) d :=
  PB.comp (f := fun p : ℤ × ℤ => (bN (decide (0 ≤ p.1)), p.1.natAbs, I p.2)) (g := fun q => q.2.1)
    hd (s1PB hd) (p2PB hd)
theorem b2PB : PB E2I encodeNat (fun p : ℤ × ℤ => bN (decide (0 ≤ p.2))) d :=
  PB.comp (f := fun p : ℤ × ℤ => (bN (decide (0 ≤ p.2)), p.2.natAbs, ([] : List Bool)))
    (g := fun q => q.1) hd (s2PB hd) (p1PB hd)
theorem m2PB : PB E2I encodeNat (fun p : ℤ × ℤ => p.2.natAbs) d :=
  PB.comp (f := fun p : ℤ × ℤ => (bN (decide (0 ≤ p.2)), p.2.natAbs, ([] : List Bool)))
    (g := fun q => q.2.1) hd (s2PB hd) (p2PB hd)

end

/-! ## Signed addition -/

/-- Positive and negative parts from sign and magnitude. -/
def Pp (b m : ℕ) : ℕ := b * m
def Nn (b m : ℕ) : ℕ := m - b * m

/-- Sign number and magnitude of `P - N`. -/
def sNum (P N : ℕ) : ℕ := 1 - ((N - P) - (N - P - 1))
def mag (P N : ℕ) : ℕ := (P - N) + (N - P)

theorem sNum_le (P N : ℕ) : sNum P N ≤ 1 := by unfold sNum; omega

theorem bN_dec (x : ℕ) (h : x ≤ 1) : bN (decide (x = 1)) = x := by
  unfold bN; split <;> simp_all <;> omega

theorem pn_val (z : ℤ) :
    (Pp (bN (decide (0 ≤ z))) z.natAbs : ℤ) - Nn (bN (decide (0 ≤ z))) z.natAbs = z := by
  unfold Pp Nn bN
  by_cases h : 0 ≤ z
  · simp [h]
  · have hz : (z.natAbs : ℤ) = -z := by omega
    simp [h, hz]

theorem sgn_pn (P N : ℕ) : sgn (decide (sNum P N = 1)) (mag P N) = (P : ℤ) - N := by
  unfold sgn sNum mag
  by_cases h : N ≤ P
  · have : 1 - (N - P - (N - P - 1)) = 1 := by omega
    simp [this]; omega
  · have : 1 - (N - P - (N - P - 1)) = 0 := by omega
    simp [this]; omega

theorem add_identity (z₁ z₂ : ℤ) :
    let b₁ := bN (decide (0 ≤ z₁)); let b₂ := bN (decide (0 ≤ z₂))
    let P := Pp b₁ z₁.natAbs + Pp b₂ z₂.natAbs
    let N := Nn b₁ z₁.natAbs + Nn b₂ z₂.natAbs
    sgn (decide (sNum P N = 1)) (mag P N) = z₁ + z₂ := by
  intro b₁ b₂ P N
  rw [sgn_pn]
  have h1 := pn_val z₁; have h2 := pn_val z₂
  simp only [P, N, b₁, b₂, Nat.cast_add]
  omega

/-- **Signed addition** in the KANNAN encoding: `I z₁ ++ I z₂ ↦ I (z₁ + z₂)`, any degree `d ≥ 2`. -/
theorem addIPB {d : ℕ} (hd : 2 ≤ d) : PB E2I I (fun p : ℤ × ℤ => p.1 + p.2) d := by
  have h1 : 1 ≤ d := by omega
  let b₁ := fun p : ℤ × ℤ => bN (decide (0 ≤ p.1))
  let b₂ := fun p : ℤ × ℤ => bN (decide (0 ≤ p.2))
  let m₁ := fun p : ℤ × ℤ => p.1.natAbs
  let m₂ := fun p : ℤ × ℤ => p.2.natAbs
  have P₁ : PB E2I encodeNat (fun p => Pp (b₁ p) (m₁ p)) d := PB.bin h1 (mulPB hd) (b1PB h1) (m1PB h1)
  have P₂ : PB E2I encodeNat (fun p => Pp (b₂ p) (m₂ p)) d := PB.bin h1 (mulPB hd) (b2PB h1) (m2PB h1)
  have N₁ : PB E2I encodeNat (fun p => Nn (b₁ p) (m₁ p)) d := PB.bin h1 (subPB h1) (m1PB h1) P₁
  have N₂ : PB E2I encodeNat (fun p => Nn (b₂ p) (m₂ p)) d := PB.bin h1 (subPB h1) (m2PB h1) P₂
  let P := fun p => Pp (b₁ p) (m₁ p) + Pp (b₂ p) (m₂ p)
  let N := fun p => Nn (b₁ p) (m₁ p) + Nn (b₂ p) (m₂ p)
  have hP : PB E2I encodeNat P d := PB.bin h1 (addPB h1) P₁ P₂
  have hN : PB E2I encodeNat N d := PB.bin h1 (addPB h1) N₁ N₂
  have hNP : PB E2I encodeNat (fun p => N p - P p) d := PB.bin h1 (subPB h1) hN hP
  have hPN : PB E2I encodeNat (fun p => P p - N p) d := PB.bin h1 (subPB h1) hP hN
  have hNP1 : PB E2I encodeNat (fun p => N p - P p - 1) d :=
    PB.bin h1 (subPB h1) hNP (constPB h1 E2I 1)
  have hD : PB E2I encodeNat (fun p => (N p - P p) - (N p - P p - 1)) d :=
    PB.bin h1 (subPB h1) hNP hNP1
  have hS : PB E2I encodeNat (fun p => sNum (P p) (N p)) d :=
    PB.bin h1 (subPB h1) (constPB h1 E2I 1) hD
  have hM : PB E2I encodeNat (fun p => mag (P p) (N p)) d := PB.bin h1 (addPB h1) hPN hNP
  have hF := PB.fanC h1 hS hM
  have hJ : PB E2I (fun q : Bool × ℕ × List Bool => encodeNat (bN q.1) ++ encodeNat q.2.1 ++ q.2.2)
      (fun p => (decide (sNum (P p) (N p) = 1), mag (P p) (N p), ([] : List Bool))) d :=
    PB.retype E2I _ _ id (fun _ => rfl) (fun p => by simp [bN_dec _ (sNum_le _ _)]) hF
  have hR := PB.comp h1 hJ (joinPB h1)
  refine PB.retype E2I I (fun p : ℤ × ℤ => p.1 + p.2) id (fun _ => rfl) (fun p => ?_) hR
  simp only [id, List.append_nil]
  congr 1
  exact (add_identity p.1 p.2).symm

/-- Any `P - N` with `P`, `N` degree-`d` machines is a degree-`d` machine into `I`. -/
theorem diffPB {α : Type} {ea : α → List Bool} {d : ℕ} (h1 : 1 ≤ d) {P N : α → ℕ} {z : α → ℤ}
    (hP : PB ea encodeNat P d) (hN : PB ea encodeNat N d) (hz : ∀ a, z a = (P a : ℤ) - N a) :
    PB ea I z d := by
  have hNP : PB ea encodeNat (fun p => N p - P p) d := PB.bin h1 (subPB h1) hN hP
  have hPN : PB ea encodeNat (fun p => P p - N p) d := PB.bin h1 (subPB h1) hP hN
  have hNP1 : PB ea encodeNat (fun p => N p - P p - 1) d :=
    PB.bin h1 (subPB h1) hNP (constPB h1 ea 1)
  have hD : PB ea encodeNat (fun p => (N p - P p) - (N p - P p - 1)) d :=
    PB.bin h1 (subPB h1) hNP hNP1
  have hS : PB ea encodeNat (fun p => sNum (P p) (N p)) d :=
    PB.bin h1 (subPB h1) (constPB h1 ea 1) hD
  have hM : PB ea encodeNat (fun p => mag (P p) (N p)) d := PB.bin h1 (addPB h1) hPN hNP
  have hF := PB.fanC h1 hS hM
  have hJ : PB ea (fun q : Bool × ℕ × List Bool => encodeNat (bN q.1) ++ encodeNat q.2.1 ++ q.2.2)
      (fun p => (decide (sNum (P p) (N p) = 1), mag (P p) (N p), ([] : List Bool))) d :=
    PB.retype ea _ _ id (fun _ => rfl) (fun p => by simp [bN_dec _ (sNum_le _ _)]) hF
  have hR := PB.comp h1 hJ (joinPB h1)
  refine PB.retype ea I z id (fun _ => rfl) (fun p => ?_) hR
  simp only [id, List.append_nil]
  rw [sgn_pn, hz]

section mulsec
variable {d : ℕ} (hd : 2 ≤ d)
include hd

theorem P1PB : PB E2I encodeNat (fun p : ℤ × ℤ => Pp (bN (decide (0 ≤ p.1))) p.1.natAbs) d :=
  PB.bin (by omega) (mulPB hd) (b1PB (by omega)) (m1PB (by omega))
theorem P2PB : PB E2I encodeNat (fun p : ℤ × ℤ => Pp (bN (decide (0 ≤ p.2))) p.2.natAbs) d :=
  PB.bin (by omega) (mulPB hd) (b2PB (by omega)) (m2PB (by omega))
theorem N1PB : PB E2I encodeNat (fun p : ℤ × ℤ => Nn (bN (decide (0 ≤ p.1))) p.1.natAbs) d :=
  PB.bin (by omega) (subPB (by omega)) (m1PB (by omega)) (P1PB hd)
theorem N2PB : PB E2I encodeNat (fun p : ℤ × ℤ => Nn (bN (decide (0 ≤ p.2))) p.2.natAbs) d :=
  PB.bin (by omega) (subPB (by omega)) (m2PB (by omega)) (P2PB hd)

/-- **Signed multiplication**: `I z₁ ++ I z₂ ↦ I (z₁ * z₂)`, any degree `d ≥ 2`. -/
theorem mulIPB : PB E2I I (fun p : ℤ × ℤ => p.1 * p.2) d := by
  have h1 : 1 ≤ d := by omega
  have hP := PB.bin h1 (addPB h1) (PB.bin h1 (mulPB hd) (P1PB hd) (P2PB hd))
    (PB.bin h1 (mulPB hd) (N1PB hd) (N2PB hd))
  have hN := PB.bin h1 (addPB h1) (PB.bin h1 (mulPB hd) (P1PB hd) (N2PB hd))
    (PB.bin h1 (mulPB hd) (N1PB hd) (P2PB hd))
  refine diffPB h1 hP hN (fun p => ?_)
  have a := pn_val p.1; have b := pn_val p.2
  push_cast
  generalize (Pp (bN (decide (0 ≤ p.1))) p.1.natAbs : ℤ) = x₁ at a ⊢
  generalize (Nn (bN (decide (0 ≤ p.1))) p.1.natAbs : ℤ) = y₁ at a ⊢
  generalize (Pp (bN (decide (0 ≤ p.2))) p.2.natAbs : ℤ) = x₂ at b ⊢
  generalize (Nn (bN (decide (0 ≤ p.2))) p.2.natAbs : ℤ) = y₂ at b ⊢
  rw [← a, ← b]; ring

/-- **Signed subtraction**: `I z₁ ++ I z₂ ↦ I (z₁ - z₂)`. -/
theorem subIPB : PB E2I I (fun p : ℤ × ℤ => p.1 - p.2) d := by
  have h1 : 1 ≤ d := by omega
  refine diffPB h1 (PB.bin h1 (addPB h1) (P1PB hd) (N2PB hd))
    (PB.bin h1 (addPB h1) (N1PB hd) (P2PB hd)) (fun p => ?_)
  have a := pn_val p.1; have b := pn_val p.2
  push_cast; omega

/-- **Signed comparison** `z₁ ≤ z₂`, as a Boolean. -/
theorem leIPB : PB E2I Computability.encodeBool (fun p : ℤ × ℤ => decide (p.1 ≤ p.2)) d := by
  have h1 : 1 ≤ d := by omega
  have h := PB.bin h1 (lePB h1) (PB.bin h1 (addPB h1) (P1PB hd) (N2PB hd))
    (PB.bin h1 (addPB h1) (N1PB hd) (P2PB hd))
  refine PB.retype E2I _ _ id (fun _ => rfl) (fun p => ?_) h
  have a := pn_val p.1; have b := pn_val p.2
  simp only [id]; congr 1; apply decide_eq_decide.2; omega

end mulsec

end TMC.Signed
end


-- ==== PEqualNP.TMC.VecI
section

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
end


-- ==== PEqualNP.TMC.Widen
section

/-! # Widening a program to more stacks

`widP h p` runs the `n`-stack program `p` on the first `n` of `m ≥ n` stacks; the others are
untouched (`wid S T`: first `n` stacks from `S`, the rest from `T`). Same step count. -/

namespace TMC.Widen
open TMC Prog

variable {n m : ℕ} (h : n ≤ m)

def widB : BB n → BB m
  | .push k f b => .push (Fin.castLE h k) f (widB b)
  | .peek k f b => .peek (Fin.castLE h k) f (widB b)
  | .pop k f b => .pop (Fin.castLE h k) f (widB b)
  | .load f b => .load f (widB b)
  | .branch c b₁ b₂ => .branch c (widB b₁) (widB b₂)
  | .done => .done

def widP : BP n → BP m
  | .blk b => .blk (widB h b)
  | .seq p q => .seq (widP p) (widP q)
  | .ite c p q => .ite c (widP p) (widP q)
  | .whil c p => .whil c (widP p)

/-- First `n` stacks from `S`, the rest from `T`. -/
def wid (S : BS n) (T : BS m) : BS m := fun j => if hj : j.val < n then S ⟨j.val, hj⟩ else T j

theorem wid_castLE (S : BS n) (T : BS m) (k : Fin n) : wid S T (Fin.castLE h k) = S k := by
  simp [wid, k.isLt]

theorem wid_update (S : BS n) (T : BS m) (k : Fin n) (l : List Bool) :
    Function.update (wid S T) (Fin.castLE h k) l = wid (Function.update S k l) T := by
  funext j
  by_cases hj : j.val < n
  · by_cases e : j = Fin.castLE h k
    · subst e; simp [wid]
    · have e' : (⟨j.val, hj⟩ : Fin n) ≠ k := fun c => e (by ext; simp [← c])
      simp [wid, hj, Function.update_of_ne e, Function.update_of_ne e']
  · have e : j ≠ Fin.castLE h k := fun c => hj (by rw [c]; exact k.isLt)
    simp [wid, hj, Function.update_of_ne e]

theorem widB_run (b : BB n) (v : Option Bool) (S : BS n) (T : BS m) :
    (widB h b).run (v, wid S T) = ((b.run (v, S)).1, wid (b.run (v, S)).2 T) := by
  induction b generalizing v S with
  | push k f b ih => simp only [widB, Blk.run, wid_castLE, wid_update, ih]
  | peek k f b ih => simp only [widB, Blk.run, wid_castLE, ih]
  | pop k f b ih => simp only [widB, Blk.run, wid_castLE, wid_update, ih]
  | load f b ih => simp only [widB, Blk.run, ih]
  | branch c b₁ b₂ ih₁ ih₂ => cases hc : c v <;> simp [widB, Blk.run, hc, ih₁, ih₂]
  | done => rfl

/-- **Widening keeps runs and step counts.** -/
theorem widP_run {p : BP n} {s s' : Option Bool × BS n} {t : ℕ} (T : BS m) (hr : Run p s s' t) :
    Run (widP h p) (s.1, wid s.2 T) (s'.1, wid s'.2 T) t := by
  induction hr with
  | blk b s =>
    have := Run.blk (widB h b) (s.1, wid s.2 T)
    rwa [widB_run] at this
  | seq _ _ ih₁ ih₂ => exact Run.seq ih₁ ih₂
  | ite_t hc _ ih => exact Run.ite_t hc ih
  | ite_f hc _ ih => exact Run.ite_f hc ih
  | whil_t hc _ _ ih₁ ih₂ => exact Run.whil_t hc ih₁ ih₂
  | whil_f hc => exact Run.whil_f hc

end TMC.Widen
end


-- ==== PEqualNP.TMC.Impl
section
set_option linter.dupNamespace false

/-! # In-place program calculus on 8 stacks

`Go p X Y t`: from stack 0 = `X` (all else empty, state `none`) the program `p` reaches stack 0 = `Y`
(all else empty, state `none`) in `t` steps. `Impl p ea eb f T L`: `p` rewrites `ea a ++ R` to
`eb (f a) ++ R` for every rest `R`, within `T N` steps where `N` is the total length, with the
new total length at most `L N`. Sequencing is `Prog.seq` (no machine-composition overhead), and
loops are `Prog.whil` with `Run.whil_iter`, so this is the layer for loop bodies. -/

namespace TMC.Impl
open TMC Prog TMC.Widen TMC.Mul TMC.Add

def S0 (X : List Bool) : BS 8 := mk8 X [] [] [] [] [] [] []

def Go (p : BP 8) (X Y : List Bool) (t : ℕ) : Prop := Run p (none, S0 X) (none, S0 Y) t

/-- Move stack 1 back onto stack 0, keeping the order. -/
def back : BP 8 := .seq (moveTo 1 [2]) (moveTo 2 [0])

theorem back_run (v : Option Bool) (Y : List Bool) :
    Run back (v, mk8 [] Y [] [] [] [] [] []) (none, S0 Y) (4 * Y.length + 4) := by
  have h1 := moveTo_run (1 : Fin 8) [2] (by simp) (by simp) v (mk8 [] Y [] [] [] [] [] [])
  have e1 : moveToS (1 : Fin 8) [2] (mk8 [] Y [] [] [] [] [] []) = mk8 [] [] Y.reverse [] [] [] [] [] := by
    funext k; fin_cases k <;> simp [moveToS, mk8]
  rw [e1] at h1
  have h2 := moveTo_run (2 : Fin 8) [0] (by simp) (by simp) none (mk8 [] [] Y.reverse [] [] [] [] [])
  have e2 : moveToS (2 : Fin 8) [0] (mk8 [] [] Y.reverse [] [] [] [] []) = S0 Y := by
    funext k; fin_cases k <;> simp [moveToS, mk8, S0]
  rw [e2] at h2
  refine (Run.seq h1 h2).retime ?_
  simp [mk8]; ring

theorem wid_mk (a b : List Bool) :
    wid (mk a b [] [] [] []) (fun _ : Fin 8 => ([] : List Bool)) = mk8 a b [] [] [] [] [] [] := by
  funext k; fin_cases k <;> simp [wid, mk, mk8]

/-- Lift a 6-stack program ending with the result on stack 1. -/
def lift6 (p : BP 6) : BP 8 := .seq (widP (by omega) p) back

theorem lift6_go {p : BP 6} {X Y : List Bool} {t : ℕ}
    (h : Run p (none, mk X [] [] [] [] []) (none, mk [] Y [] [] [] []) t) :
    Go (lift6 p) X Y (t + (4 * Y.length + 4)) := by
  have := widP_run (m := 8) (by omega) (fun _ => []) h
  simp only [wid_mk] at this
  exact Run.seq this (back_run none Y)

/-- Lift an 8-stack program ending with the result on stack 1. -/
def lift8 (p : BP 8) : BP 8 := .seq p back

theorem lift8_go {p : BP 8} {X Y : List Bool} {t : ℕ}
    (h : Run p (none, mk8 X [] [] [] [] [] [] []) (none, mk8 [] Y [] [] [] [] [] []) t) :
    Go (lift8 p) X Y (t + (4 * Y.length + 4)) :=
  Run.seq h (back_run none Y)

structure Impl {α β : Type} (p : BP 8) (ea : α → List Bool) (eb : β → List Bool) (f : α → β)
    (T L : ℕ → ℕ) : Prop where
  go : ∀ a R, ∃ t, t ≤ T (ea a ++ R).length ∧ Go p (ea a ++ R) (eb (f a) ++ R) t
  len : ∀ a R, (eb (f a) ++ R).length ≤ L (ea a ++ R).length
  mT : Monotone T
  mL : Monotone L

theorem Impl.seq {α β γ : Type} {p q : BP 8} {ea : α → List Bool} {eb : β → List Bool}
    {ec : γ → List Bool} {f : α → β} {g : β → γ} {T₁ L₁ T₂ L₂ : ℕ → ℕ}
    (h₁ : Impl p ea eb f T₁ L₁) (h₂ : Impl q eb ec g T₂ L₂) :
    Impl (.seq p q) ea ec (fun a => g (f a)) (fun N => T₁ N + T₂ (L₁ N)) (fun N => L₂ (L₁ N)) := by
  refine ⟨fun a R => ?_, fun a R => ?_, fun x y h => ?_, fun x y h => h₂.mL (h₁.mL h)⟩
  · obtain ⟨t₁, ht₁, r₁⟩ := h₁.go a R
    obtain ⟨t₂, ht₂, r₂⟩ := h₂.go (f a) R
    exact ⟨_, Nat.add_le_add ht₁ (ht₂.trans (h₂.mT (h₁.len a R))), Run.seq r₁ r₂⟩
  · exact (h₂.len (f a) R).trans (h₂.mL (h₁.len a R))
  · exact Nat.add_le_add (h₁.mT h) (h₂.mT (h₁.mL h))

/-- **Frame**: anything below the operands is carried along. -/
theorem Impl.frame {α β γ : Type} {p : BP 8} {ea : α → List Bool} {eb : β → List Bool}
    {f : α → β} {T L : ℕ → ℕ} (ec : γ → List Bool) (h : Impl p ea eb f T L) :
    Impl p (fun q : α × γ => ea q.1 ++ ec q.2) (fun q : β × γ => eb q.1 ++ ec q.2)
      (fun q => (f q.1, q.2)) T L := by
  refine ⟨fun q R => ?_, fun q R => ?_, h.mT, h.mL⟩
  · obtain ⟨t, ht, r⟩ := h.go q.1 (ec q.2 ++ R)
    simp only [List.append_assoc] at ht r ⊢
    exact ⟨t, ht, r⟩
  · have := h.len q.1 (ec q.2 ++ R)
    simpa only [List.append_assoc] using this

/-- Same program, new typed view. -/
theorem Impl.retype {α α' β β' : Type} {p : BP 8} {ea : α → List Bool} {eb : β → List Bool}
    {f : α → β} {T L : ℕ → ℕ} (ea' : α' → List Bool) (eb' : β' → List Bool) (f' : α' → β')
    (φ : α' → α) (hin : ∀ x, ea' x = ea (φ x)) (hout : ∀ x, eb' (f' x) = eb (f (φ x)))
    (h : Impl p ea eb f T L) : Impl p ea' eb' f' T L := by
  refine ⟨fun x R => ?_, fun x R => ?_, h.mT, h.mL⟩
  · rw [hin, hout]; exact h.go (φ x) R
  · rw [hin, hout]; exact h.len (φ x) R

/-- Weaken the bounds. -/
theorem Impl.mono {α β : Type} {p : BP 8} {ea : α → List Bool} {eb : β → List Bool}
    {f : α → β} {T L T' L' : ℕ → ℕ} (h : Impl p ea eb f T L) (hT : ∀ N, T N ≤ T' N)
    (hL : ∀ N, L N ≤ L' N) (mT : Monotone T') (mL : Monotone L') : Impl p ea eb f T' L' :=
  ⟨fun a R => by obtain ⟨t, ht, r⟩ := h.go a R; exact ⟨t, ht.trans (hT _), r⟩,
   fun a R => (h.len a R).trans (hL _), mT, mL⟩

/-- Package a 6-stack "stack 0 → stack 1" run lemma as an `Impl`. -/
theorem impl6 {α β : Type} {p : BP 6} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    {T₀ : ℕ → ℕ} (e g : ℕ) (mT₀ : Monotone T₀)
    (hrun : ∀ a R, ∃ t, t ≤ T₀ (ea a ++ R).length ∧
      Run p (none, mk (ea a ++ R) [] [] [] [] []) (none, mk [] (eb (f a) ++ R) [] [] [] []) t)
    (hlen : ∀ a R, (eb (f a) ++ R).length ≤ e * (ea a ++ R).length + g) :
    Impl (lift6 p) ea eb f (fun N => T₀ N + (4 * (e * N + g) + 4)) (fun N => e * N + g) := by
  refine ⟨fun a R => ?_, hlen, fun x y h => ?_, TimedNum.monoLin e g⟩
  · obtain ⟨t, ht, hr⟩ := hrun a R
    exact ⟨_, Nat.add_le_add ht (by have := hlen a R; omega), lift6_go hr⟩
  · have := mT₀ h; have := Nat.mul_le_mul_left e h; show _ ≤ _; omega

/-- Package an 8-stack "stack 0 → stack 1" run lemma as an `Impl`. -/
theorem impl8 {α β : Type} {p : BP 8} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    {T₀ : ℕ → ℕ} (e g : ℕ) (mT₀ : Monotone T₀)
    (hrun : ∀ a R, ∃ t, t ≤ T₀ (ea a ++ R).length ∧
      Run p (none, mk8 (ea a ++ R) [] [] [] [] [] [] []) (none, mk8 [] (eb (f a) ++ R) [] [] [] [] [] []) t)
    (hlen : ∀ a R, (eb (f a) ++ R).length ≤ e * (ea a ++ R).length + g) :
    Impl (lift8 p) ea eb f (fun N => T₀ N + (4 * (e * N + g) + 4)) (fun N => e * N + g) := by
  refine ⟨fun a R => ?_, hlen, fun x y h => ?_, TimedNum.monoLin e g⟩
  · obtain ⟨t, ht, hr⟩ := hrun a R
    exact ⟨_, Nat.add_le_add ht (by have := hlen a R; omega), lift8_go hr⟩
  · have := mT₀ h; have := Nat.mul_le_mul_left e h; show _ ≤ _; omega

/-! ## Natural-number operations -/

section nat
open TMC.AddBits TMC.ZipNat TMC.Cmp TMC.ZipN TMC.Calc TMC.MulMath TMC.MulPass PEqualNP.CircuitLowerBounds

abbrev E2N : ℕ × ℕ → List Bool := fun p => encodeNat p.1 ++ encodeNat p.2

theorem len_pairs_bits (a : ℕ) : (pairs (Nat.bits a)).length = 2 * (Nat.bits a).length := length_pairs _

/-- Any `progNR` calculator operation, in place. -/
theorem progNR_impl (stp o : Bool → Bool → Bool → Bool) (fe : Bool → List Bool) (clr : Bool → Bool)
    (f : ℕ × ℕ → ℕ) (hfe : ∀ c, (fe c).length ≤ 1)
    (hf : ∀ p : ℕ × ℕ, f p = if clr (st stp (Nat.bits p.1) (Nat.bits p.2)
      (max (Nat.bits p.1).length (Nat.bits p.2).length)) then 0
      else val (resN stp o fe (Nat.bits p.1) (Nat.bits p.2)))
    (hl : ∀ p : ℕ × ℕ, (encodeNat (f p)).length ≤ (E2N p).length + 2) :
    Impl (lift6 (progNR stp o fe clr)) E2N encodeNat f (fun N => 12 * N + 50) (fun N => N + 2) := by
  refine ⟨fun p R => ?_, fun p R => ?_, TimedNum.monoLin 12 50, fun x y h => by show x + 2 ≤ y + 2; omega⟩
  · obtain ⟨t, ht, hr⟩ := progNR_run stp o fe clr (Nat.bits p.1) (Nat.bits p.2) R hfe
    have hout : encodeNat (f p) = pairs (if clr (st stp (Nat.bits p.1) (Nat.bits p.2)
          (max (Nat.bits p.1).length (Nat.bits p.2).length)) then [] else
          norm (resN stp o fe (Nat.bits p.1) (Nat.bits p.2))) ++ [false] := by
      rw [hf]
      split_ifs
      · rfl
      · show pairs (Nat.bits _) ++ [false] = _
        rw [bits_val_norm]
    have e_in : E2N p ++ R = pairs (Nat.bits p.1) ++ false :: (pairs (Nat.bits p.2) ++ false :: R) := by
      simp [E2N, encodeNat, pairs]
    have e_out : encodeNat (f p) ++ R = pairs (if clr (st stp (Nat.bits p.1) (Nat.bits p.2)
          (max (Nat.bits p.1).length (Nat.bits p.2).length)) then [] else
          norm (resN stp o fe (Nat.bits p.1) (Nat.bits p.2))) ++ false :: R := by
      rw [hout]; simp
    have hg := lift6_go hr
    rw [← e_in, ← e_out] at hg
    refine ⟨_, ?_, hg⟩
    have h1 := hl p
    have h2 := len_pairs_bits p.1
    have h3 := len_pairs_bits p.2
    have : (E2N p ++ R).length = (pairs (Nat.bits p.1)).length + (pairs (Nat.bits p.2)).length + 2 + R.length := by
      rw [e_in]; simp; omega
    simp only [List.length_append] at *
    have hm : max (Nat.bits p.1).length (Nat.bits p.2).length ≤ (Nat.bits p.1).length + (Nat.bits p.2).length :=
      max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    omega
  · have := hl p; simp only [List.length_append] at *; omega

theorem addImpl : Impl (lift6 (progNR (fun c x y => maj x y c) (fun c x y => sbit x y c) cst (fun _ => false)))
    E2N encodeNat (fun p => p.1 + p.2) (fun N => 12 * N + 50) (fun N => N + 2) := by
  refine progNR_impl _ _ _ _ (fun p => p.1 + p.2) (fun c => by cases c <;> simp [cst]) (fun p => ?_) (fun p => ?_)
  · simp only [Bool.false_eq_true, ite_false, resN, obits, st_add]
    have hadd := addc_prefix false (Nat.bits p.1) (Nat.bits p.2) _ le_rfl
    rw [List.drop_eq_nil_of_le (le_max_left _ _), List.drop_eq_nil_of_le (le_max_right _ _)] at hadd
    have hcst : ∀ c, addc c [] [] = cst c := fun c => by cases c <;> simp [addc, cst]
    rw [hcst] at hadd
    have : (List.map (fun j => sbit (hd0 (List.drop j (Nat.bits p.1))) (hd0 (List.drop j (Nat.bits p.2)))
        (cs false (Nat.bits p.1) (Nat.bits p.2) j)) (List.range (max (Nat.bits p.1).length (Nat.bits p.2).length))) =
        List.map (ob false (Nat.bits p.1) (Nat.bits p.2)) (List.range (max (Nat.bits p.1).length (Nat.bits p.2).length)) := rfl
    rw [this, ← hadd, TMC.MulMath.val_addc, val_bits, val_bits]
    simp
  · have := TimedNum.addTB.len p; simp only [NumKit.E2N] at this; simpa using this

theorem subImpl : Impl (lift6 (progNR TMC.Sub.bor TMC.Sub.dif (fun _ => []) id))
    E2N encodeNat (fun p => p.1 - p.2) (fun N => 12 * N + 50) (fun N => N + 2) := by
  refine progNR_impl _ _ _ _ (fun p => p.1 - p.2) (by simp) (fun p => ?_) (fun p => ?_)
  · have hi := TMC.Sub.sub_inv (Nat.bits p.1) (Nat.bits p.2) (max (Nat.bits p.1).length (Nat.bits p.2).length)
    have hl := TMC.Sub.val_obits_lt TMC.Sub.bor TMC.Sub.dif (Nat.bits p.1) (Nat.bits p.2)
      (max (Nat.bits p.1).length (Nat.bits p.2).length)
    rw [val_take_len _ _ (le_max_left _ _), val_take_len _ _ (le_max_right _ _), val_bits, val_bits] at hi
    simp only [resN, List.append_nil, id]
    generalize val (obits TMC.Sub.bor TMC.Sub.dif (Nat.bits p.1) (Nat.bits p.2) _) = vo at *
    generalize 2 ^ _ = P at *
    cases h : st TMC.Sub.bor (Nat.bits p.1) (Nat.bits p.2) (max (Nat.bits p.1).length (Nat.bits p.2).length) <;>
      simp [h] at hi ⊢ <;> omega
  · have := TimedNum.subTB.len p; simp only [NumKit.E2N] at this; simp at this ⊢; omega

theorem mulImpl : Impl (lift8 mulProg) E2N encodeNat (fun p => p.1 * p.2)
    (fun N => (10 * N ^ 2 + 20 * N + 60) + (4 * (1 * N + 0) + 4)) (fun N => 1 * N + 0) := by
  refine impl8 1 0 (fun x y h => by have := Nat.pow_le_pow_left h 2; show _ ≤ _; omega)
    (fun p R => ?_) (fun p R => ?_)
  · obtain ⟨t, ht, hr⟩ := mulProg_run (Nat.bits p.1) (Nat.bits p.2) R
    have hv : val (Ps (Nat.bits p.1) (Nat.bits p.2) (Nat.bits p.1).length) = p.1 * p.2 := by
      rw [TMC.MulMath.val_Ps, List.take_of_length_le le_rfl, val_bits, val_bits]
    have e_in : E2N p ++ R = pairs (Nat.bits p.1) ++ false :: (pairs (Nat.bits p.2) ++ false :: R) := by
      simp [E2N, encodeNat, pairs]
    have e_out : encodeNat (p.1 * p.2) ++ R =
        pairs (norm (Ps (Nat.bits p.1) (Nat.bits p.2) (Nat.bits p.1).length)) ++ false :: R := by
      rw [← hv]; show pairs (Nat.bits _) ++ [false] ++ R = _; rw [bits_val_norm]; simp
    rw [e_in, e_out]
    refine ⟨t, ht.trans ?_, hr⟩
    have h2 := len_pairs_bits p.1
    have h3 := len_pairs_bits p.2
    simp only [List.length_append, List.length_cons] at *
    nlinarith
  · have := TimedNum.mulTB.len p; simp only [NumKit.E2N] at this; simp at this ⊢; omega

theorem wid_mk0 (a : List Bool) :
    wid (mk a [] [] [] [] []) (fun _ : Fin 8 => ([] : List Bool)) = S0 a := by
  funext k; fin_cases k <;> simp [wid, mk, S0, mk8]

/-- Push a constant, in one step. -/
def pushI (k : ℕ) : BP 8 := widP (by omega) (.blk (pushL 0 (encodeNat k).reverse .done))

theorem pushImpl (k : ℕ) : Impl (pushI k) (fun _ : Unit => ([] : List Bool)) encodeNat (fun _ => k)
    (fun _ => 1) (fun N => 1 * N + (encodeNat k).length) := by
  refine ⟨fun _ R => ⟨1, le_rfl, ?_⟩, fun _ R => by simp; omega, fun _ _ _ => le_rfl, TimedNum.monoLin 1 _⟩
  have h := Run.blk (pushL 0 (encodeNat k).reverse .done) (none, mk R [] [] [] [] [])
  rw [run_pushL] at h
  have e : Blk.run (Blk.done : BB 6) ((none : Option Bool), Function.update (mk R [] [] [] [] []) 0
      ((encodeNat k).reverse.reverse ++ mk R [] [] [] [] [] 0)) = (none, mk (encodeNat k ++ R) [] [] [] [] []) := by
    simp only [Blk.run]; congr 1; funext j; fin_cases j <;> simp [mk, Function.update_apply]
  rw [e] at h
  have := widP_run (m := 8) (by omega) (fun _ => []) h
  simp only [wid_mk0] at this
  exact this

/-- Drop the top number. -/
def dropI : BP 8 := movePairs 0 []

theorem dropImpl : Impl dropI encodeNat (fun _ : Unit => ([] : List Bool)) (fun _ => ())
    (fun N => 1 * N + 3) (fun N => 1 * N + 0) := by
  refine ⟨fun a R => ?_, fun a R => by simp, TimedNum.monoLin 1 3, TimedNum.monoLin 1 0⟩
  have h := movePairs_run (0 : Fin 8) [] (by simp) (by simp) (Nat.bits a) R none (S0 (encodeNat a ++ R))
    (by simp [S0, mk8, encodeNat, pairs])
  have e : (fun k => if k = (0 : Fin 8) then R else if k ∈ ([] : List (Fin 8)) then
      pairs (Nat.bits a).reverse ++ S0 (encodeNat a ++ R) k else S0 (encodeNat a ++ R) k) = S0 R := by
    funext k; fin_cases k <;> simp [S0, mk8]
  rw [e] at h
  refine ⟨_, ?_, h⟩
  have := len_pairs_bits a
  simp [encodeNat] at this ⊢; omega

abbrev E3N : ℕ × ℕ × ℕ → List Bool := fun p => encodeNat p.1 ++ encodeNat p.2.1 ++ encodeNat p.2.2

theorem len_enc (a : ℕ) : (encodeNat a).length = 2 * (Nat.bits a).length + 1 := by
  have := len_pairs_bits a; simp [encodeNat] at this ⊢; omega

theorem dupImpl : Impl (lift6 TMC.Stack.dupP) encodeNat E2N (fun a => (a, a))
    (fun N => (4 * N + 16) + (4 * (2 * N + 0) + 4)) (fun N => 2 * N + 0) := by
  refine impl6 2 0 (TimedNum.monoLin 4 16) (fun a R => ?_) (fun a R => ?_)
  · have h := TMC.Stack.dupP_run (Nat.bits a) R
    rw [← TMC.Stack.enc_split] at h
    have e : pairs (Nat.bits a) ++ false :: (encodeNat a ++ R) = E2N (a, a) ++ R := by
      rw [TMC.Stack.enc_split]; simp [E2N, TMC.Stack.enc_split]
    rw [e] at h
    refine ⟨_, ?_, h⟩
    have := len_enc a; simp only [List.length_append]; omega
  · have := len_enc a; simp only [E2N, List.length_append]; omega

theorem swapImpl : Impl (lift6 TMC.Stack.swapP) E2N E2N (fun p => (p.2, p.1))
    (fun N => (4 * N + 20) + (4 * (1 * N + 0) + 4)) (fun N => 1 * N + 0) := by
  refine impl6 1 0 (TimedNum.monoLin 4 20) (fun p R => ?_) (fun p R => ?_)
  · obtain ⟨t, ht, h⟩ := TMC.Stack.swapP_run (Nat.bits p.1) (Nat.bits p.2) R
    have e1 : pairs (Nat.bits p.1) ++ false :: (pairs (Nat.bits p.2) ++ false :: R) = E2N p ++ R := by
      simp [E2N, TMC.Stack.enc_split]
    have e2 : pairs (Nat.bits p.2) ++ false :: (pairs (Nat.bits p.1) ++ false :: R) = E2N (p.2, p.1) ++ R := by
      simp [E2N, TMC.Stack.enc_split]
    rw [e1, e2] at h
    refine ⟨t, ht.trans ?_, h⟩
    have := len_enc p.1; have := len_enc p.2; simp only [E2N, List.length_append]; omega
  · simp only [E2N, List.length_append]; omega

theorem overImpl : Impl (lift6 TMC.Stack.overP) E2N E3N (fun p => (p.2, p.1, p.2))
    (fun N => (6 * N + 30) + (4 * (2 * N + 0) + 4)) (fun N => 2 * N + 0) := by
  refine impl6 2 0 (TimedNum.monoLin 6 30) (fun p R => ?_) (fun p R => ?_)
  · obtain ⟨t, ht, h⟩ := TMC.Stack.overP_run (Nat.bits p.1) (Nat.bits p.2) R
    have e1 : pairs (Nat.bits p.1) ++ (false :: (pairs (Nat.bits p.2) ++ (false :: R))) = E2N p ++ R := by
      simp [E2N, TMC.Stack.enc_split]
    have e2 : pairs (Nat.bits p.2) ++ (false :: (pairs (Nat.bits p.1) ++ (false :: (pairs (Nat.bits p.2) ++ (false :: R))))) =
        E3N (p.2, p.1, p.2) ++ R := by
      simp [E3N, TMC.Stack.enc_split]
    rw [e2, e1] at h
    refine ⟨t, ht.trans ?_, h⟩
    have := len_enc p.1; have := len_enc p.2; simp only [E2N, List.length_append]; omega
  · have := len_enc p.1; have := len_enc p.2; simp only [E2N, E3N, List.length_append]; omega

theorem rotImpl : Impl (lift6 TMC.Stack.rotP) E3N E3N (fun p => (p.2.1, p.2.2, p.1))
    (fun N => (4 * N + 30) + (4 * (1 * N + 0) + 4)) (fun N => 1 * N + 0) := by
  refine impl6 1 0 (TimedNum.monoLin 4 30) (fun p R => ?_) (fun p R => ?_)
  · obtain ⟨t, ht, h⟩ := TMC.Stack.rotP_run (Nat.bits p.1) (Nat.bits p.2.1) (Nat.bits p.2.2) R
    have e1 : pairs (Nat.bits p.1) ++ (false :: (pairs (Nat.bits p.2.1) ++ (false :: (pairs (Nat.bits p.2.2) ++ (false :: R))))) =
        E3N p ++ R := by
      simp [E3N, TMC.Stack.enc_split]
    have e2 : pairs (Nat.bits p.2.1) ++ (false :: (pairs (Nat.bits p.2.2) ++ (false :: (pairs (Nat.bits p.1) ++ (false :: R))))) =
        E3N (p.2.1, p.2.2, p.1) ++ R := by
      simp [E3N, TMC.Stack.enc_split]
    rw [e2, e1] at h
    refine ⟨t, ht.trans ?_, h⟩
    have := len_enc p.1; have := len_enc p.2.1; have := len_enc p.2.2
    simp only [E3N, List.length_append]; omega
  · simp only [E3N, List.length_append]; omega

end nat

end TMC.Impl
end


-- ==== PEqualNP.TMC.MoveNat
section

/-! # Moving one encoded number between stacks, order kept

`moveNat a b c`: from stack `a` = `encodeNat x ++ R` to stack `b` (prepending `encodeNat x`), through
the temporary stack `c` (left as it was). Generic in the number of stacks. -/

namespace TMC.MoveNat
open TMC Prog PEqualNP.CircuitLowerBounds

variable {n : ℕ}

def moveNat (a b c : Fin n) : BP n :=
  .seq (.blk (TMC.B.pushC c false .done)) (.seq (movePairs a [c])
    (.seq (.blk (TMC.B.pushC b false .done)) (movePairs c [b])))

theorem moveNat_run (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (x : ℕ) (R : List Bool) (v : Option Bool) (S : BS n) (hS : S a = encodeNat x ++ R) :
    Run (moveNat a b c) (v, S)
      (none, Function.update (Function.update S a R) b (encodeNat x ++ S b))
      (4 * (Nat.bits x).length + 8) := by
  -- step 1: separator on c
  let S1 := Function.update S c (false :: S c)
  have h1 := Run.blk (TMC.B.pushC c false .done : BB n) (v, S)
  have e1 : Blk.run (TMC.B.pushC c false .done : BB n) (v, S) = (v, S1) := rfl
  rw [e1] at h1
  -- step 2: pairs of x from a to c (reversed)
  have hS1a : S1 a = pairs (Nat.bits x) ++ false :: R := by
    simp [S1, Function.update_of_ne hac, hS, TMC.Stack.enc_split]
  have h2 := movePairs_run a [c] (by simpa using hac) (by simp) (Nat.bits x) R v S1 hS1a
  let S2 : BS n := fun k => if k = a then R else if k ∈ [c] then pairs (Nat.bits x).reverse ++ S1 k else S1 k
  -- step 3: separator on b
  have h3 := Run.blk (TMC.B.pushC b false .done : BB n) (none, S2)
  let S3 := Function.update S2 b (false :: S2 b)
  have e3 : Blk.run (TMC.B.pushC b false .done : BB n) (none, S2) = (none, S3) := rfl
  rw [e3] at h3
  -- step 4: pairs from c to b (reversed back)
  have hS3c : S3 c = pairs (Nat.bits x).reverse ++ false :: S c := by
    simp [S3, S2, S1, Function.update_of_ne hbc.symm, hac.symm]
  have h4 := movePairs_run c [b] (by simpa using hbc.symm) (by simp) (Nat.bits x).reverse (S c) none S3 hS3c
  have hfin : (fun k => if k = c then S c else if k ∈ [b] then pairs (Nat.bits x).reverse.reverse ++ S3 k else S3 k) =
      Function.update (Function.update S a R) b (encodeNat x ++ S b) := by
    funext k
    by_cases kc : k = c
    · subst kc; simp [Function.update_of_ne hbc.symm, hac.symm]
    by_cases kb : k = b
    · subst kb
      simp [S3, S2, S1, Function.update_of_ne hbc, hab.symm, hbc, encodeNat, pairs]
    by_cases ka : k = a
    · subst ka; simp [S3, S2, kb, kc, Function.update_of_ne kb]
    · simp [S3, S2, S1, kb, kc, ka, Function.update_of_ne kb, Function.update_of_ne kc, Function.update_of_ne ka]
  rw [hfin] at h4
  refine (Run.seq h1 (Run.seq h2 (Run.seq h3 h4))).retime ?_
  simp; omega

end TMC.MoveNat
end


-- ==== PEqualNP.TMC.Loop
section

/-! # Record loops

`loopP body`: while stack 0 is nonempty, run `body`. If stack 0 holds the concatenation of nonempty
records `rs` and each pass of `body` consumes exactly one record (from state `none` to state `none`,
with the other stacks going from `G i` to `G (i+1)`), the loop runs all `|rs|` passes and stops with
stack 0 empty. The time is the sum of the pass times plus `3` per pass plus `2`. -/

namespace TMC.Loop
open TMC Prog

variable {n : ℕ} [NeZero n]

/-- Load the head of stack 0 (if any) into the state. -/
def pk : BB n := .peek 0 (fun _ o => o) .done

def loopP (body : BP n) : BP n :=
  .seq (.blk pk) (.whil (fun v => v.isSome) (.seq (.blk (TMC.B.clr .done)) (.seq body (.blk pk))))

/-- Stack 0 holds the records from `i` on; the others are `G i`. -/
def St (rs : List (List Bool)) (G : ℕ → BS n) (i : ℕ) : BS n :=
  Function.update (G i) 0 (rs.drop i).flatten

theorem pk_run (v : Option Bool) (S : BS n) : Blk.run (pk : BB n) (v, S) = ((S 0).head?, S) := rfl

theorem head_St (rs : List (List Bool)) (hne : ∀ r ∈ rs, r ≠ []) (G : ℕ → BS n) (i : ℕ) :
    ((St rs G i 0).head?).isSome = decide (i < rs.length) := by
  simp only [St, Function.update_self]
  by_cases hi : i < rs.length
  · rw [List.drop_eq_getElem_cons hi]
    have := hne _ (List.getElem_mem hi)
    obtain ⟨x, l, hx⟩ := List.exists_cons_of_ne_nil this
    simp [hx, hi]
  · rw [List.drop_eq_nil_of_le (by omega)]; simp [hi]

/-- **Record loop.** -/
theorem loopP_run (body : BP n) (rs : List (List Bool)) (hne : ∀ r ∈ rs, r ≠ []) (G : ℕ → BS n)
    (T : ℕ → ℕ) (hb : ∀ i < rs.length, Run body (none, St rs G i) (none, St rs G (i + 1)) (T i))
    (v : Option Bool) :
    Run (loopP body) (v, St rs G 0) (((St rs G rs.length) 0).head?, St rs G rs.length)
      (1 + ((∑ i ∈ Finset.range rs.length, (T i + 2 + 1)) + 1)) := by
  have h0 := Run.blk (pk : BB n) (v, St rs G 0)
  rw [pk_run] at h0
  let F : ℕ → Option Bool × BS n := fun i => ((St rs G i 0).head?, St rs G i)
  have hw := Run.whil_iter (c := fun v : Option Bool => v.isSome)
    (body := .seq (.blk (TMC.B.clr .done)) (.seq body (.blk pk))) rs.length F (fun i => T i + 2)
    (fun i hi => ⟨by simp [F, head_St rs hne, hi], ?_⟩) (by simp [F, head_St rs hne])
  · exact Run.seq h0 hw
  · have c1 := Run.blk (TMC.B.clr .done : BB n) (F i)
    have e1 : Blk.run (TMC.B.clr .done : BB n) (F i) = (none, St rs G i) := rfl
    rw [e1] at c1
    have c3 := Run.blk (pk : BB n) (none, St rs G (i + 1))
    rw [pk_run] at c3
    refine (Run.seq c1 (Run.seq (hb i hi) c3)).retime ?_
    omega

end TMC.Loop
end


-- ==== PEqualNP.TMC.Side
section

/-! # A side store on stack 8 (9 stacks)

`encs xs` = the numbers `xs` encoded one after another. `moveN a b c k` moves `k` numbers from stack
`a` to stack `b` (their order reverses, each number's bits kept). `Impl` programs (8 stacks) run with
any side contents on stack 8 (`up_go`). -/

namespace TMC.Side
open TMC Prog TMC.Widen TMC.Impl TMC.MoveNat PEqualNP.CircuitLowerBounds

def encs (xs : List ℕ) : List Bool := xs.flatMap encodeNat

def moveN {n : ℕ} (a b c : Fin n) : ℕ → BP n
  | 0 => .blk (TMC.B.clr .done)
  | k + 1 => .seq (moveNat a b c) (moveN a b c k)

theorem moveN_run {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∀ (xs : List ℕ) (R : List Bool) (v : Option Bool) (S : BS n), S a = encs xs ++ R →
    Run (moveN a b c xs.length) (v, S)
      (none, Function.update (Function.update S a R) b (encs xs.reverse ++ S b))
      (xs.foldr (fun x t => 4 * (Nat.bits x).length + 8 + t) 1)
  | [], R, v, S, hS => by
    have h := Run.blk (TMC.B.clr .done : BB n) (v, S)
    have e : Function.update (Function.update S a R) b (encs ([] : List ℕ).reverse ++ S b) = S := by
      simp [encs] at hS ⊢; rw [← hS]; simp
    rw [e]; exact h
  | x :: xs, R, v, S, hS => by
    have h1 := moveNat_run a b c hab hac hbc x (encs xs ++ R) v S (by rw [hS]; simp [encs])
    have h2 := moveN_run a b c hab hac hbc xs R none
      (Function.update (Function.update S a (encs xs ++ R)) b (encodeNat x ++ S b))
      (by rw [Function.update_of_ne hab, Function.update_self])
    have e : Function.update (Function.update (Function.update (Function.update S a (encs xs ++ R)) b
        (encodeNat x ++ S b)) a R) b (encs xs.reverse ++ (Function.update (Function.update S a
        (encs xs ++ R)) b (encodeNat x ++ S b)) b) =
        Function.update (Function.update S a R) b (encs (x :: xs).reverse ++ S b) := by
      funext k
      by_cases kb : k = b
      · subst kb; simp [encs]
      · by_cases ka : k = a
        · subst ka; simp [kb]
        · simp [kb, ka]
    rw [e] at h2
    exact Run.seq h1 h2

/-- Nine stacks: stack 0 = `X`, stack 8 = `Z`, the rest empty. -/
def S9 (X Z : List Bool) : BS 9 := Function.update (fun j : Fin 9 => if j = 8 then Z else []) 0 X

def up (p : BP 8) : BP 9 := widP (by omega) p

theorem wid_S0 (X Z : List Bool) : wid (S0 X) (fun j : Fin 9 => if j = 8 then Z else []) = S9 X Z := by
  funext k; fin_cases k <;> simp [wid, S0, S9, TMC.Mul.mk8, Function.update_apply]

/-- An 8-stack in-place run, with any side store. -/
theorem up_go {p : BP 8} {X Y : List Bool} {t : ℕ} (Z : List Bool) (h : Go p X Y t) :
    Run (up p) (none, S9 X Z) (none, S9 Y Z) t := by
  have := widP_run (m := 9) (by omega) (fun j : Fin 9 => if j = 8 then Z else []) h
  rw [wid_S0, wid_S0] at this; exact this

/-- Bring the `k` stored numbers onto stack 0 (reversed), leaving the store empty. -/
theorem load_run (zs : List ℕ) (X : List Bool) (v : Option Bool) :
    Run (moveN (8 : Fin 9) 0 2 zs.length) (v, S9 X (encs zs))
      (none, S9 (encs zs.reverse ++ X) []) (zs.foldr (fun x t => 4 * (Nat.bits x).length + 8 + t) 1) := by
  have h := moveN_run (8 : Fin 9) 0 2 (by decide) (by decide) (by decide) zs [] v (S9 X (encs zs))
    (by simp [S9])
  have e : Function.update (Function.update (S9 X (encs zs)) 8 []) 0 (encs zs.reverse ++ S9 X (encs zs) 0) =
      S9 (encs zs.reverse ++ X) [] := by
    funext k; fin_cases k <;> simp [S9, Function.update_apply]
  rwa [e] at h

/-- Put the top `k` numbers of stack 0 into the (empty) store (reversed). -/
theorem store_run (ws : List ℕ) (X : List Bool) (v : Option Bool) :
    Run (moveN (0 : Fin 9) 8 2 ws.length) (v, S9 (encs ws ++ X) [])
      (none, S9 X (encs ws.reverse)) (ws.foldr (fun x t => 4 * (Nat.bits x).length + 8 + t) 1) := by
  have h := moveN_run (0 : Fin 9) 8 2 (by decide) (by decide) (by decide) ws X v (S9 (encs ws ++ X) [])
    (by simp [S9])
  have e : Function.update (Function.update (S9 (encs ws ++ X) []) 0 X) 8 (encs ws.reverse ++ S9 (encs ws ++ X) [] 8) =
      S9 X (encs ws.reverse) := by
    funext k; fin_cases k <;> simp [S9, Function.update_apply]
  rwa [e] at h

end TMC.Side
end


-- ==== PEqualNP.TMC.Fold
section

/-! # Folding an in-place step over a stream of records

State: `K` numbers in the side store. Records: on stack 0. Each pass loads the state, runs an
`Impl` step on `(state, record)`, and stores the new state. The loop computes `rs.foldl g z₀`. -/

namespace TMC.Fold
open TMC Prog TMC.Impl TMC.Side TMC.Loop PEqualNP.CircuitLowerBounds

def body (K : ℕ) (p : BP 8) : BP 9 :=
  .seq (moveN (8 : Fin 9) 0 2 K) (.seq (up p) (moveN (0 : Fin 9) 8 2 K))

def foldP (K : ℕ) (p : BP 8) : BP 9 := loopP (body K p)

theorem len_encs (xs : List ℕ) : (encs xs).length = xs.foldr (fun x t => 2 * (Nat.bits x).length + 1 + t) 0 := by
  induction xs with
  | nil => simp [encs]
  | cons x xs ih =>
    simp only [encs, List.flatMap_cons, List.length_append, List.foldr_cons] at ih ⊢
    rw [ih, TMC.Impl.len_enc]

theorem move_time (xs : List ℕ) :
    xs.foldr (fun x t => 4 * (Nat.bits x).length + 8 + t) 1 ≤ 2 * (encs xs).length + 8 * xs.length + 1 := by
  rw [len_encs]
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.foldr_cons, List.length_cons] at ih ⊢; omega

theorem encs_append (xs ys : List ℕ) : encs (xs ++ ys) = encs xs ++ encs ys := by
  simp [encs]

theorem encs_reverse_len (xs : List ℕ) : (encs xs.reverse).length = (encs xs).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons, encs_append, List.length_append, ih]
    simp [encs]; omega

theorem flatten_map {ρ : Type} (er : ρ → List Bool) (l : List ρ) : (l.map er).flatten = l.flatMap er := by
  induction l <;> simp_all

theorem len_drop_flatMap {ρ : Type} (er : ρ → List Bool) :
    ∀ (l : List ρ) (i : ℕ), ((l.drop i).flatMap er).length ≤ (l.flatMap er).length
  | [], i => by simp
  | x :: l, 0 => le_rfl
  | x :: l, i + 1 => by
    have := len_drop_flatMap er l i
    simp only [List.drop_succ_cons, List.flatMap_cons, List.length_append]; omega

variable {ρ : Type} (er : ρ → List Bool) (g : List ℕ → ρ → List ℕ)

/-- The state after the first `i` records. -/
def stt (z₀ : List ℕ) (rs : List ρ) (i : ℕ) : List ℕ := (rs.take i).foldl g z₀

theorem stt_succ (z₀ : List ℕ) (rs : List ρ) (i : ℕ) (hi : i < rs.length) :
    stt g z₀ rs (i + 1) = g (stt g z₀ rs i) rs[i] := by
  unfold stt
  rw [List.take_succ, List.getElem?_eq_getElem hi, List.foldl_append]
  rfl

/-- A fold step on `K`-number states: rewrites `encs zs.reverse ++ er r ++ R` to
`encs (g zs r).reverse ++ R` whenever `zs` has length `K`. -/
structure Step (K : ℕ) (p : BP 8) (T : ℕ → ℕ) : Prop where
  go : ∀ zs r R, zs.length = K → ∃ t, t ≤ T (encs zs.reverse ++ er r ++ R).length ∧
    Go p (encs zs.reverse ++ er r ++ R) (encs (g zs r).reverse ++ R) t
  mT : Monotone T

theorem Impl.toStep {K : ℕ} {p : BP 8} {T L : ℕ → ℕ}
    (hp : Impl p (fun q : List ℕ × ρ => encs q.1.reverse ++ er q.2) encs
      (fun q => (g q.1 q.2).reverse) T L) : Step er g K p T :=
  ⟨fun zs r R _ => hp.go (zs, r) R, hp.mT⟩

/-- **Fold loop.** -/
theorem foldP_run {K : ℕ} {p : BP 8} {T : ℕ → ℕ}
    (hp : Step er g K p T)
    (hK : ∀ zs r, zs.length = K → (g zs r).length = K)
    (hne : ∀ r, er r ≠ [])
    (z₀ : List ℕ) (hz₀ : z₀.length = K) (rs : List ρ) (B : ℕ)
    (hB : ∀ i ≤ rs.length, (encs (stt g z₀ rs i)).length ≤ B) (v : Option Bool) :
    ∃ t, t ≤ rs.length * (T (B + (rs.flatMap er).length) + 4 * B + 16 * K + 5) + 2 ∧
      Run (foldP K p) (v, S9 (rs.flatMap er) (encs z₀))
        (none, S9 [] (encs (rs.foldl g z₀))) t := by
  have hlen : ∀ i, (stt g z₀ rs i).length = K := by
    intro i; unfold stt
    induction (rs.take i) using List.reverseRecOn with
    | nil => simpa using hz₀
    | append_singleton l r ih => rw [List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]; exact hK _ _ ih
  let G : ℕ → BS 9 := fun i j => if j = 8 then encs (stt g z₀ rs i) else []
  have hSt : ∀ i, St (rs.map er) G i = S9 ((rs.drop i).flatMap er) (encs (stt g z₀ rs i)) := by
    intro i; funext k
    simp only [St, S9, G, ← List.map_drop, flatten_map]
  -- per-pass runs
  have pass : ∀ i (hi : i < rs.length), ∃ t, t ≤ T (B + (rs.flatMap er).length) + 4 * B + 16 * K + 2 ∧
      Run (body K p) (none, St (rs.map er) G i) (none, St (rs.map er) G (i + 1)) t := by
    intro i hi
    rw [hSt, hSt]
    set zs := stt g z₀ rs i
    set r := rs[i]
    set X := (rs.drop (i + 1)).flatMap er
    have hdrop : (rs.drop i).flatMap er = er r ++ X := by
      rw [List.drop_eq_getElem_cons hi, List.flatMap_cons]
    rw [hdrop]
    have l1 := load_run zs (er r ++ X) none
    rw [hlen i] at l1
    obtain ⟨t2, ht2, r2⟩ := hp.go zs r X (hlen i)
    have u2 := up_go [] r2
    have l3 := store_run (g zs r).reverse X none
    rw [List.length_reverse, hK _ _ (hlen i), List.reverse_reverse] at l3
    have hnext : stt g z₀ rs (i + 1) = g zs r := stt_succ g z₀ rs i hi
    rw [hnext]
    refine ⟨_, ?_, Run.seq l1 (Run.seq (by simpa [List.append_assoc] using u2) l3)⟩
    -- time
    have m1 := move_time zs
    have m3 := move_time (g zs r).reverse
    have bz : (encs zs).length ≤ B := hB i hi.le
    have bz' : (encs (g zs r)).length ≤ B := by rw [← hnext]; exact hB (i + 1) hi
    rw [encs_reverse_len, List.length_reverse, hK _ _ (hlen i)] at m3
    rw [hlen i] at m1
    have hin : (encs zs.reverse ++ er r ++ X).length ≤ B + (rs.flatMap er).length := by
      have : (er r ++ X).length ≤ (rs.flatMap er).length := by
        rw [← hdrop]; exact len_drop_flatMap er rs i
      simp only [List.length_append, encs_reverse_len] at this ⊢; omega
    have := hp.mT hin
    have ht2' : t2 ≤ T (encs zs.reverse ++ er r ++ X).length := ht2
    omega
  choose tt htt hrun using pass
  let T' : ℕ → ℕ := fun i => if h : i < rs.length then tt i h else 0
  have hl := loopP_run (body K p) (rs.map er) (by simpa using fun r _ => hne r) G T'
    (fun i hi => by
      have hi' : i < rs.length := by simpa using hi
      simpa [T', hi'] using hrun i hi') v
  rw [hSt, hSt] at hl
  simp only [List.length_map] at hl
  have hfin : stt g z₀ rs rs.length = rs.foldl g z₀ := by simp [stt]
  rw [hfin, List.drop_length] at hl
  simp only [List.flatMap_nil, S9, Function.update_self, List.head?_nil] at hl
  refine ⟨_, ?_, hl⟩
  have : ∑ i ∈ Finset.range rs.length, (T' i + 2 + 1) ≤
      ∑ _i ∈ Finset.range rs.length, (T (B + (rs.flatMap er).length) + 4 * B + 16 * K + 5) := by
    apply Finset.sum_le_sum; intro i hi
    have hi' : i < rs.length := Finset.mem_range.1 hi
    simp only [T', hi', dite_true]; have := htt i hi'; omega
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at this
  omega

end TMC.Fold
end


-- ==== PEqualNP.TMC.FoldMain
section

/-! # The fold loop as a timed machine

`foldMain K p z₀`: push the initial state `z₀` into the side store, fold `p` over the records on
the input stack, move the final state to the output stack. `foldMain_time`: an explicit
`ComputableInTime` bound for `rs ↦ rs.foldl g z₀` (input `rs.flatMap er`, output `encs (state)`). -/

namespace TMC.FoldMain
open TMC Prog TMC.Impl TMC.Side TMC.Fold PEqualNP.CircuitLowerBounds

/-- Push a list onto stack `a` (generic stack count). -/
def pushLn {n : ℕ} (a : Fin n) : List Bool → BB n → BB n
  | [], b => b
  | x :: l, b => TMC.B.pushC a x (pushLn a l b)

theorem run_pushLn {n : ℕ} (a : Fin n) (l : List Bool) (b : BB n) (v : Option Bool) (S : BS n) :
    Blk.run (pushLn a l b) (v, S) = Blk.run b (v, Function.update S a (l.reverse ++ S a)) := by
  induction l generalizing S with
  | nil => simp [pushLn]
  | cons x l ih =>
    simp only [pushLn, TMC.B.pushC, Blk.run, ih]
    congr 2; funext k
    by_cases h : k = a
    · subst h; simp
    · simp [Function.update_of_ne h]

def foldMain (K : ℕ) (p : BP 8) (z₀ : List ℕ) : BP 9 :=
  .seq (.blk (pushLn (8 : Fin 9) (encs z₀).reverse (TMC.B.clr .done)))
    (.seq (foldP K p) (.seq (moveTo (8 : Fin 9) [2]) (moveTo (2 : Fin 9) [1])))

theorem initS0 (X : List Bool) : Prog.initS (Γ := fun _ : Fin 9 => Bool) 0 X = S9 X [] := by
  funext k; fin_cases k <;> rfl

theorem initS1 (Y : List Bool) : Prog.initS (Γ := fun _ : Fin 9 => Bool) 1 Y =
    fun k : Fin 9 => if k = 1 then Y else [] := by
  funext k; fin_cases k <;> rfl

theorem len_le_flatMap {ρ : Type} (er : ρ → List Bool) (hne : ∀ r, er r ≠ []) :
    ∀ rs : List ρ, rs.length ≤ (rs.flatMap er).length
  | [] => by simp
  | r :: rs => by
    have := List.length_pos_iff.2 (hne r)
    have ih := len_le_flatMap er hne rs
    simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega

variable {ρ : Type} (er : ρ → List Bool) (g : List ℕ → ρ → List ℕ)

/-- **The fold loop as a timed machine.** `B` bounds every intermediate encoded state. -/
theorem foldMain_time {K : ℕ} {p : BP 8} {T : ℕ → ℕ}
    (hp : Step er g K p T)
    (hK : ∀ zs r, zs.length = K → (g zs r).length = K) (hne : ∀ r, er r ≠ [])
    (z₀ : List ℕ) (hz₀ : z₀.length = K) (B : ℕ → ℕ) (mB : Monotone B)
    (hB : ∀ (rs : List ρ) i, i ≤ rs.length → (encs (stt g z₀ rs i)).length ≤ B (rs.flatMap er).length) :
    PEqualNP.Library.ComputableInTime (fun rs : List ρ => rs.flatMap er) encs (fun rs => rs.foldl g z₀)
      (fun N => N * (T (B N + N) + 4 * B N + 16 * K + 5) + 4 * B N + 8) := by
  refine computableInTime (Γ := fun _ : Fin 9 => Bool) (σ := Option Bool) _ _ _ (foldMain K p z₀) 0 1 none
    (Equiv.refl _) (Equiv.refl _) _ (fun rs => ?_)
  simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS0, initS1]
  obtain ⟨t, ht, hr⟩ := foldP_run er g hp hK hne z₀ hz₀ rs (B (rs.flatMap er).length) (fun i hi => hB rs i hi) none
  -- prelude
  have h1 := Run.blk (pushLn (8 : Fin 9) (encs z₀).reverse (TMC.B.clr .done)) (none, S9 (rs.flatMap er) [])
  have e1 : Blk.run (pushLn (8 : Fin 9) (encs z₀).reverse (TMC.B.clr .done)) (none, S9 (rs.flatMap er) []) =
      (none, S9 (rs.flatMap er) (encs z₀)) := by
    rw [run_pushLn]; simp only [TMC.B.clr, Blk.run]; congr 1
    funext k; fin_cases k <;> simp [S9, Function.update_apply]
  rw [e1] at h1
  -- postlude
  set Y := encs (rs.foldl g z₀)
  have h3 := moveTo_run (8 : Fin 9) [2] (by decide) (by simp) none (S9 [] Y)
  have e3 : moveToS (8 : Fin 9) [2] (S9 [] Y) = fun k : Fin 9 => if k = 2 then Y.reverse else [] := by
    funext k; fin_cases k <;> simp [moveToS, S9, Function.update_apply]
  rw [e3] at h3
  have h4 := moveTo_run (2 : Fin 9) [1] (by decide) (by simp) none (fun k : Fin 9 => if k = 2 then Y.reverse else [])
  have e4 : moveToS (2 : Fin 9) [1] (fun k : Fin 9 => if k = 2 then Y.reverse else []) =
      fun k : Fin 9 => if k = 1 then Y else [] := by
    funext k; fin_cases k <;> simp [moveToS]
  rw [e4] at h4
  refine ⟨_, ?_, Run.seq h1 (Run.seq hr (Run.seq h3 h4))⟩
  -- time: |rs| ≤ N since records are nonempty; |Y| ≤ B
  have hY : Y.length ≤ B (rs.flatMap er).length := by
    have := hB rs rs.length le_rfl; simpa [stt] using this
  have hrs : rs.length ≤ (rs.flatMap er).length := len_le_flatMap er hne rs
  have hmono : rs.length * (T (B (rs.flatMap er).length + (rs.flatMap er).length) + 4 * B (rs.flatMap er).length + 16 * K + 5) ≤
      (rs.flatMap er).length * (T (B (rs.flatMap er).length + (rs.flatMap er).length) + 4 * B (rs.flatMap er).length + 16 * K + 5) :=
    Nat.mul_le_mul_right _ hrs
  have hs8 : (S9 [] Y 8).length = Y.length := by simp [S9, Function.update_apply]
  simp only [hs8, if_true, List.length_reverse]
  omega

/-! ## Demo: the sum of an unbounded list of numbers -/

/-- One-number state `[acc]`, record `a`: `acc ↦ acc + a`. -/
def sumG (zs : List ℕ) (a : ℕ) : List ℕ := [zs.headD 0 + a]

theorem sumStep : Step encodeNat sumG 1 (lift6 (TMC.Calc.progNR (fun c x y => TMC.Add.maj x y c)
    (fun c x y => TMC.Add.sbit x y c) TMC.Add.cst (fun _ => false))) (fun N => 12 * N + 50) := by
  refine ⟨fun zs a R hz => ?_, TimedNum.monoLin 12 50⟩
  obtain ⟨z, rfl⟩ : ∃ z, zs = [z] := by
    match zs, hz with
    | [z], _ => exact ⟨z, rfl⟩
  obtain ⟨t, ht, h⟩ := addImpl.go (z, a) R
  exact ⟨t, by simpa [encs, E2N] using ht, by simpa [encs, E2N, sumG] using h⟩

theorem sumG_fold : ∀ (rs : List ℕ) (z : ℕ), rs.foldl sumG [z] = [z + rs.sum]
  | [], z => by simp
  | a :: rs, z => by
    rw [List.foldl_cons, show sumG [z] a = [z + a] from rfl, sumG_fold rs (z + a)]
    simp [List.sum_cons]; omega

theorem stt_sum (rs : List ℕ) (i : ℕ) : stt sumG [0] rs i = [(rs.take i).sum] := by
  simp [stt, sumG_fold]

theorem size_sum_le : ∀ rs : List ℕ, rs.sum.size ≤ (rs.flatMap encodeNat).length
  | [] => by simp
  | a :: rs => by
    have h1 := TimedNum.size_add_le a rs.sum
    have h2 := size_sum_le rs
    have h3 := TimedNum.len_encodeNat a
    simp only [List.sum_cons, List.flatMap_cons, List.length_append]
    have : max a.size rs.sum.size ≤ a.size + rs.sum.size := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    omega

theorem len_take_flatMap (rs : List ℕ) (i : ℕ) :
    ((rs.take i).flatMap encodeNat).length ≤ (rs.flatMap encodeNat).length := by
  conv_rhs => rw [← List.take_append_drop i rs]
  rw [List.flatMap_append, List.length_append]
  exact Nat.le_add_right _ _

/-- **Demo**: summing a list of any length, as one timed machine (`N` = input length). -/
theorem sum_time : PEqualNP.Library.ComputableInTime (fun rs : List ℕ => rs.flatMap encodeNat) encs
    (fun rs => [rs.sum]) (fun N => N * ((12 * ((2 * N + 1) + N) + 50) + 4 * (2 * N + 1) + 16 * 1 + 5) +
      4 * (2 * N + 1) + 8) := by
  have h := foldMain_time encodeNat sumG sumStep (fun zs r hz => rfl) (fun r => by simp [encodeNat])
    [0] rfl (fun N => 2 * N + 1) (TimedNum.monoLin 2 1) (fun rs i _ => ?_)
  · have e : ∀ rs : List ℕ, rs.foldl sumG [0] = [rs.sum] := fun rs => by simp [sumG_fold]
    simp only [e] at h
    exact h
  · rw [stt_sum]
    have := size_sum_le (rs.take i)
    have := len_take_flatMap rs i
    simp only [encs, List.flatMap_cons, List.flatMap_nil, List.append_nil, TimedNum.len_encodeNat]
    omega

end TMC.FoldMain
end


-- ==== PEqualNP.TMC.StackOps
section

/-! # Stack scripts over lists of numbers

`LOp p F P T L`: on any stack `encs ws ++ R` with `P ws`, program `p` leaves `encs (F ws) ++ R`
within `T N` steps (`N` = total length), the new total length at most `L N`. Scripts compose with
`LOp.seq`. Ops: binary arithmetic, `dup`, `swap`, `push k`, and `roll j` (bring the number below the
top `j` to the top). -/

namespace TMC.StackOps
open TMC Prog TMC.Impl TMC.Side TMC.MoveNat PEqualNP.CircuitLowerBounds

structure LOp (p : BP 8) (F : List ℕ → List ℕ) (P : List ℕ → Prop) (T L : ℕ → ℕ) : Prop where
  go : ∀ ws R, P ws → ∃ t, t ≤ T (encs ws ++ R).length ∧ Go p (encs ws ++ R) (encs (F ws) ++ R) t
  len : ∀ ws R, P ws → (encs (F ws) ++ R).length ≤ L (encs ws ++ R).length
  mT : Monotone T
  mL : Monotone L

theorem LOp.seq {p q : BP 8} {F G : List ℕ → List ℕ} {P Q : List ℕ → Prop} {T₁ L₁ T₂ L₂ : ℕ → ℕ}
    (h₁ : LOp p F P T₁ L₁) (h₂ : LOp q G Q T₂ L₂) (hPQ : ∀ ws, P ws → Q (F ws)) :
    LOp (.seq p q) (fun ws => G (F ws)) P (fun N => T₁ N + T₂ (L₁ N)) (fun N => L₂ (L₁ N)) := by
  refine ⟨fun ws R hP => ?_, fun ws R hP => ?_, fun x y h => Nat.add_le_add (h₁.mT h) (h₂.mT (h₁.mL h)),
    fun x y h => h₂.mL (h₁.mL h)⟩
  · obtain ⟨t₁, ht₁, r₁⟩ := h₁.go ws R hP
    obtain ⟨t₂, ht₂, r₂⟩ := h₂.go (F ws) R (hPQ ws hP)
    exact ⟨_, Nat.add_le_add ht₁ (ht₂.trans (h₂.mT (h₁.len ws R hP))), Run.seq r₁ r₂⟩
  · exact (h₂.len _ R (hPQ ws hP)).trans (h₂.mL (h₁.len ws R hP))

theorem LOp.weaken {p : BP 8} {F : List ℕ → List ℕ} {P P' : List ℕ → Prop} {T L : ℕ → ℕ}
    (h : LOp p F P T L) (hP : ∀ ws, P' ws → P ws) : LOp p F P' T L :=
  ⟨fun ws R h' => h.go ws R (hP ws h'), fun ws R h' => h.len ws R (hP ws h'), h.mT, h.mL⟩

theorem encs_cons (x : ℕ) (ws : List ℕ) : encs (x :: ws) = encodeNat x ++ encs ws := by simp [encs]

/-- A binary operation on the top two numbers. -/
def bin (op : ℕ → ℕ → ℕ) : List ℕ → List ℕ
  | x :: y :: r => op x y :: r
  | ws => ws

theorem LOp.ofBin {p : BP 8} {op : ℕ → ℕ → ℕ} {T L : ℕ → ℕ}
    (h : Impl p E2N encodeNat (fun q : ℕ × ℕ => op q.1 q.2) T L) :
    LOp p (bin op) (fun ws => 2 ≤ ws.length) T L := by
  refine ⟨fun ws R hl => ?_, fun ws R hl => ?_, h.mT, h.mL⟩
  all_goals
    match ws, hl with
    | x :: y :: r, _ =>
      have e1 : encs (x :: y :: r) ++ R = E2N (x, y) ++ (encs r ++ R) := by simp [encs, E2N]
      have e2 : encs (bin op (x :: y :: r)) ++ R = encodeNat (op x y) ++ (encs r ++ R) := by simp [encs, bin]
      first
        | (rw [e1, e2]; exact h.go (x, y) (encs r ++ R))
        | (rw [e1, e2]; exact h.len (x, y) (encs r ++ R))

def dupF : List ℕ → List ℕ
  | x :: r => x :: x :: r
  | ws => ws

theorem dupL : LOp (lift6 TMC.Stack.dupP) dupF (fun ws => 1 ≤ ws.length)
    (fun N => (4 * N + 16) + (4 * (2 * N + 0) + 4)) (fun N => 2 * N + 0) := by
  refine ⟨fun ws R hl => ?_, fun ws R hl => ?_, dupImpl.mT, dupImpl.mL⟩
  all_goals
    match ws, hl with
    | x :: r, _ =>
      have e1 : encs (x :: r) ++ R = encodeNat x ++ (encs r ++ R) := by simp [encs]
      have e2 : encs (dupF (x :: r)) ++ R = E2N (x, x) ++ (encs r ++ R) := by simp [encs, dupF, E2N]
      first
        | (rw [e1, e2]; exact dupImpl.go x (encs r ++ R))
        | (rw [e1, e2]; exact dupImpl.len x (encs r ++ R))

def swapF : List ℕ → List ℕ
  | x :: y :: r => y :: x :: r
  | ws => ws

theorem swapL : LOp (lift6 TMC.Stack.swapP) swapF (fun ws => 2 ≤ ws.length)
    (fun N => (4 * N + 20) + (4 * (1 * N + 0) + 4)) (fun N => 1 * N + 0) := by
  refine ⟨fun ws R hl => ?_, fun ws R hl => ?_, swapImpl.mT, swapImpl.mL⟩
  all_goals
    match ws, hl with
    | x :: y :: r, _ =>
      have e1 : encs (x :: y :: r) ++ R = E2N (x, y) ++ (encs r ++ R) := by simp [encs, E2N]
      have e2 : encs (swapF (x :: y :: r)) ++ R = E2N (y, x) ++ (encs r ++ R) := by simp [encs, swapF, E2N]
      first
        | (rw [e1, e2]; exact swapImpl.go (x, y) (encs r ++ R))
        | (rw [e1, e2]; exact swapImpl.len (x, y) (encs r ++ R))

theorem pushL (k : ℕ) : LOp (pushI k) (fun ws => k :: ws) (fun _ => True)
    (fun _ => 1) (fun N => 1 * N + (encodeNat k).length) := by
  refine ⟨fun ws R _ => ?_, fun ws R _ => ?_, (pushImpl k).mT, (pushImpl k).mL⟩
  · have := (pushImpl k).go () (encs ws ++ R); simpa [encs] using this
  · have := (pushImpl k).len () (encs ws ++ R); simpa [encs] using this

/-- Bring the number below the top `j` numbers to the top. -/
def rollF (j : ℕ) (ws : List ℕ) : List ℕ := ws.getD j 0 :: (ws.take j ++ ws.drop (j + 1))

def rollI (j : ℕ) : BP 8 :=
  .seq (moveN (0 : Fin 8) 3 2 j) (.seq (moveNat (0 : Fin 8) 4 2)
    (.seq (moveN (3 : Fin 8) 0 2 j) (moveNat (4 : Fin 8) 0 2)))

theorem encs_len_take_drop (ws : List ℕ) (j : ℕ) (hj : j < ws.length) :
    encs ws = encs (ws.take j) ++ (encodeNat (ws.getD j 0) ++ encs (ws.drop (j + 1))) := by
  have e : ws.drop j = ws[j] :: ws.drop (j + 1) := List.drop_eq_getElem_cons hj
  have e2 : ws.getD j 0 = ws[j] := by simp [List.getD, hj]
  rw [e2]
  calc encs ws = encs (ws.take j ++ ws.drop j) := by rw [List.take_append_drop]
    _ = _ := by rw [e]; simp only [encs, List.flatMap_append, List.flatMap_cons, List.append_assoc]

theorem rollL (j : ℕ) : LOp (rollI j) (rollF j) (fun ws => j < ws.length)
    (fun N => 4 * N + 16 * j + 20) (fun N => 1 * N + 0) := by
  refine ⟨fun ws R hj => ?_, fun ws R hj => ?_, fun x y h => by show 4 * x + 16 * j + 20 ≤ 4 * y + 16 * j + 20; omega, TimedNum.monoLin 1 0⟩
  · set xs := ws.take j
    set x := ws.getD j 0
    set ys := ws.drop (j + 1)
    have hxs : xs.length = j := by simp [xs]; omega
    have hX : encs ws ++ R = encs xs ++ (encodeNat x ++ (encs ys ++ R)) := by
      rw [encs_len_take_drop ws j hj]; simp only [List.append_assoc]; rfl
    have h1 := moveN_run (0 : Fin 8) 3 2 (by decide) (by decide) (by decide) xs
      (encodeNat x ++ (encs ys ++ R)) none (S0 (encs ws ++ R)) (by rw [hX]; rfl)
    set S1 := Function.update (Function.update (S0 (encs ws ++ R)) 0 (encodeNat x ++ (encs ys ++ R))) 3
      (encs xs.reverse ++ S0 (encs ws ++ R) 3)
    have h2 := moveNat_run (0 : Fin 8) 4 2 (by decide) (by decide) (by decide) x (encs ys ++ R) none S1
      (by simp [S1])
    set S2 := Function.update (Function.update S1 0 (encs ys ++ R)) 4 (encodeNat x ++ S1 4)
    have h3 := moveN_run (3 : Fin 8) 0 2 (by decide) (by decide) (by decide) xs.reverse [] none S2
      (by simp [S2, S1, S0, TMC.Mul.mk8])
    set S3 := Function.update (Function.update S2 3 []) 0 (encs xs.reverse.reverse ++ S2 0)
    have h4 := moveNat_run (4 : Fin 8) 0 2 (by decide) (by decide) (by decide) x [] none S3
      (by simp [S3, S2, S1, S0, TMC.Mul.mk8])
    have hfin : Function.update (Function.update S3 4 []) 0 (encodeNat x ++ S3 0) =
        S0 (encs (rollF j ws) ++ R) := by
      funext k; fin_cases k <;>
        simp [S3, S2, S1, S0, TMC.Mul.mk8, rollF, Function.update_apply, encs, x, xs, ys]
    rw [hfin] at h4
    rw [List.length_reverse, hxs] at h3
    rw [hxs] at h1
    refine ⟨_, ?_, Run.seq h1 (Run.seq h2 (Run.seq h3 h4))⟩
    have m1 := TMC.Fold.move_time xs
    have m3 := TMC.Fold.move_time xs.reverse
    rw [TMC.Fold.encs_reverse_len, List.length_reverse] at m3
    have hx := TMC.Impl.len_enc x
    have hN : (encs ws ++ R).length = (encs xs).length + (encodeNat x).length + (encs ys).length + R.length := by
      rw [hX]; simp; omega
    rw [hxs] at m1 m3
    omega
  · have hX : encs (rollF j ws) ++ R = encodeNat (ws.getD j 0) ++ (encs (ws.take j) ++ (encs (ws.drop (j+1)) ++ R)) := by
      simp [rollF, encs]
    have hY : encs ws ++ R = encs (ws.take j) ++ (encodeNat (ws.getD j 0) ++ (encs (ws.drop (j + 1)) ++ R)) := by
      rw [encs_len_take_drop ws j hj]; simp only [List.append_assoc]
    rw [hX, hY]; simp; omega

/-- Put the top number below the next `j` numbers. -/
def buryF (j : ℕ) : List ℕ → List ℕ
  | x :: ws => ws.take j ++ x :: ws.drop j
  | [] => []

def buryI (j : ℕ) : BP 8 :=
  .seq (moveNat (0 : Fin 8) 4 2) (.seq (moveN (0 : Fin 8) 3 2 j)
    (.seq (moveNat (4 : Fin 8) 0 2) (moveN (3 : Fin 8) 0 2 j)))

theorem buryL (j : ℕ) : LOp (buryI j) (buryF j) (fun ws => j < ws.length)
    (fun N => 4 * N + 16 * j + 20) (fun N => 1 * N + 0) := by
  refine ⟨fun ws R hj => ?_, fun ws R hj => ?_, fun x y h => by show 4 * x + 16 * j + 20 ≤ 4 * y + 16 * j + 20; omega,
    TimedNum.monoLin 1 0⟩
  · match ws, hj with
    | x :: ws, hj =>
    simp only [List.length_cons] at hj
    set xs := ws.take j
    set ys := ws.drop j
    have hxs : xs.length = j := by simp [xs]; omega
    have hW : encs ws = encs xs ++ encs ys := by
      simp only [encs, xs, ys]; rw [← List.flatMap_append, List.take_append_drop]
    have h1 := moveNat_run (0 : Fin 8) 4 2 (by decide) (by decide) (by decide) x (encs ws ++ R) none
      (S0 (encs (x :: ws) ++ R)) (by simp [S0, TMC.Mul.mk8, encs])
    set S1 := Function.update (Function.update (S0 (encs (x :: ws) ++ R)) 0 (encs ws ++ R)) 4
      (encodeNat x ++ S0 (encs (x :: ws) ++ R) 4)
    have h2 := moveN_run (0 : Fin 8) 3 2 (by decide) (by decide) (by decide) xs (encs ys ++ R) none S1
      (by simp [S1, hW])
    set S2 := Function.update (Function.update S1 0 (encs ys ++ R)) 3 (encs xs.reverse ++ S1 3)
    have h3 := moveNat_run (4 : Fin 8) 0 2 (by decide) (by decide) (by decide) x [] none S2
      (by simp [S2, S1, S0, TMC.Mul.mk8])
    set S3 := Function.update (Function.update S2 4 []) 0 (encodeNat x ++ S2 0)
    have h4 := moveN_run (3 : Fin 8) 0 2 (by decide) (by decide) (by decide) xs.reverse [] none S3
      (by simp [S3, S2, S1, S0, TMC.Mul.mk8])
    have hfin : Function.update (Function.update S3 3 []) 0 (encs xs.reverse.reverse ++ S3 0) =
        S0 (encs (buryF j (x :: ws)) ++ R) := by
      funext k; fin_cases k <;> simp [S3, S2, S1, S0, TMC.Mul.mk8, buryF, encs, xs, ys]
    rw [hfin] at h4
    rw [List.length_reverse, hxs] at h4
    rw [hxs] at h2
    refine ⟨_, ?_, Run.seq h1 (Run.seq h2 (Run.seq h3 h4))⟩
    have m1 := TMC.Fold.move_time xs
    have m3 := TMC.Fold.move_time xs.reverse
    rw [TMC.Fold.encs_reverse_len, List.length_reverse] at m3
    have hx := TMC.Impl.len_enc x
    have hN : (encs (x :: ws) ++ R).length = (encodeNat x).length + (encs xs).length + (encs ys).length + R.length := by
      simp [encs_cons, hW]; omega
    rw [hxs] at m1 m3
    omega
  · match ws, hj with
    | x :: ws, hj =>
    have : encs ws = encs (ws.take j) ++ encs (ws.drop j) := by
      simp only [encs]; rw [← List.flatMap_append, List.take_append_drop]
    have e : encs (buryF j (x :: ws)) ++ R = encs (ws.take j) ++ (encodeNat x ++ (encs (ws.drop j) ++ R)) := by
      simp [buryF, encs]
    have e2 : encs (x :: ws) ++ R = encodeNat x ++ (encs (ws.take j) ++ (encs (ws.drop j) ++ R)) := by
      rw [encs_cons, this]; simp
    rw [e, e2]; simp; omega

theorem rollF_app (A B : List ℕ) (x : ℕ) : rollF A.length (A ++ x :: B) = x :: (A ++ B) := by
  simp [rollF]

theorem buryF_app (A B : List ℕ) (x : ℕ) : buryF A.length (x :: (A ++ B)) = A ++ x :: B := by
  simp [buryF]

end TMC.StackOps
end


-- ==== PEqualNP.TMC.RowCheck
section

/-! # Demo: checking `a * y ≤ d` on every row of an unbounded stream

Records `(a, d)`; state `[y, acc]`; each pass sets `acc := acc * [a*y ≤ d]`, by a 17-op stack
script (`roll`, `dup`, `swap`, `push`, `mul`, `sub`). -/

namespace TMC.RowCheck
open TMC Prog TMC.Impl TMC.Side TMC.StackOps TMC.Fold PEqualNP.CircuitLowerBounds

theorem len_bin (op : ℕ → ℕ → ℕ) (ws : List ℕ) (h : 2 ≤ ws.length) : (bin op ws).length = ws.length - 1 := by
  match ws, h with | x :: y :: r, _ => simp [bin]
theorem len_dup (ws : List ℕ) (h : 1 ≤ ws.length) : (dupF ws).length = ws.length + 1 := by
  match ws, h with | x :: r, _ => simp [dupF]
theorem len_swap (ws : List ℕ) (h : 2 ≤ ws.length) : (swapF ws).length = ws.length := by
  match ws, h with | x :: y :: r, _ => simp [swapF]
theorem len_roll (j : ℕ) (ws : List ℕ) (h : j < ws.length) : (rollF j ws).length = ws.length := by
  simp [rollF]; omega

theorem four (ws : List ℕ) (h : ws.length = 4) : ∃ acc y a d, ws = [acc, y, a, d] := by
  match ws, h with | [acc, y, a, d], _ => exact ⟨acc, y, a, d, rfl⟩

/-- `acc * [a*y ≤ d]`, as the script computes it. -/
def ok (y a d : ℕ) : ℕ := 1 - ((a * y - d) - (a * y - d - 1))

macro "pq" : tactic => `(tactic| (intro ws h; obtain ⟨acc, y, a, d, hw⟩ := four ws h; subst hw; simp [rollF, dupF, swapF, bin]))

/-- The row-check step: `[acc, y, a, d] ↦ [acc * ok, y]`. -/
theorem step : ∃ (p : BP 8) (T : ℕ → ℕ), Monotone T ∧ ∀ acc y a d R, ∃ t,
    t ≤ T (encs [acc, y, a, d] ++ R).length ∧
    Go p (encs [acc, y, a, d] ++ R) (encs [acc * ok y a d, y] ++ R) t := by
  have mulL := LOp.ofBin (op := fun x y => x * y) mulImpl
  have subL := LOp.ofBin (op := fun x y => x - y) subImpl
  have s1 := (rollL 1).weaken (P' := fun ws => ws.length = 4) (fun ws h => by omega)
  have s2 := LOp.seq s1 dupL (by pq)
  have s3 := LOp.seq s2 (rollL 3) (by pq)
  have s4 := LOp.seq s3 mulL (by pq)
  have s5 := LOp.seq s4 (rollL 3) (by pq)
  have s6 := LOp.seq s5 swapL (by pq)
  have s7 := LOp.seq s6 subL (by pq)
  have s8 := LOp.seq s7 dupL (by pq)
  have s9 := LOp.seq s8 (pushL 1) (by pq)
  have s10 := LOp.seq s9 swapL (by pq)
  have s11 := LOp.seq s10 subL (by pq)
  have s12 := LOp.seq s11 swapL (by pq)
  have s13 := LOp.seq s12 subL (by pq)
  have s14 := LOp.seq s13 (pushL 1) (by pq)
  have s15 := LOp.seq s14 subL (by pq)
  have s16 := LOp.seq s15 (rollL 2) (by pq)
  have s17 := LOp.seq s16 mulL (by pq)
  have key : ∀ acc y a d, (fun ws => bin (fun x y => x * y) (rollF 2 (bin (fun x y => x - y)
      (1 :: bin (fun x y => x - y) (swapF (bin (fun x y => x - y) (swapF (1 :: dupF (bin (fun x y => x - y)
      (swapF (rollF 3 (bin (fun x y => x * y) (rollF 3 (dupF (rollF 1 ws)))))))))))))))
      [acc, y, a, d] = [acc * ok y a d, y] := by
    intro acc y a d; simp [rollF, dupF, swapF, bin, ok]
  exact ⟨_, _, s17.mT, fun acc y a d R => by
    obtain ⟨t, ht, hr⟩ := s17.go [acc, y, a, d] R rfl
    exact ⟨t, ht, by rw [← key acc y a d]; exact hr⟩⟩

theorem ok_eq (y a d : ℕ) : ok y a d = if a * y ≤ d then 1 else 0 := by
  unfold ok; split_ifs with h <;> omega

/-- Fold step on state `[y, acc]` and record `(a, d)`. -/
def g (zs : List ℕ) (r : ℕ × ℕ) : List ℕ :=
  match zs with
  | [y, acc] => [y, acc * ok y r.1 r.2]
  | _ => zs

def er (r : ℕ × ℕ) : List Bool := encs [r.1, r.2]

theorem fold_g (y : ℕ) : ∀ (rows : List (ℕ × ℕ)) (acc : ℕ),
    rows.foldl g [y, acc] = [y, acc * if (∀ r ∈ rows, r.1 * y ≤ r.2) then 1 else 0]
  | [], acc => by simp
  | r :: rows, acc => by
    rw [List.foldl_cons, show g [y, acc] r = [y, acc * ok y r.1 r.2] from rfl, fold_g y rows, ok_eq]
    have hc : (∀ r' ∈ r :: rows, r'.1 * y ≤ r'.2) ↔ (r.1 * y ≤ r.2 ∧ ∀ r' ∈ rows, r'.1 * y ≤ r'.2) :=
      List.forall_mem_cons
    by_cases h1 : r.1 * y ≤ r.2 <;> by_cases h2 : ∀ r ∈ rows, r.1 * y ≤ r.2
    · rw [if_pos h1, if_pos h2, if_pos (hc.2 ⟨h1, h2⟩)]; simp
    · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 (hc.1 h).2)]; simp
    · rw [if_neg h1, if_pos h2, if_neg (fun h => h1 (hc.1 h).1)]; simp
    · rw [if_neg h1, if_neg h2, if_neg (fun h => h1 (hc.1 h).1)]; simp

/-- **Demo**: for a fixed `y`, decide `a * y ≤ d` for every row `(a, d)` of a stream of any length,
as one timed machine (output `[y, 1]` if all rows pass, else `[y, 0]`). -/
theorem rowCheck_time (y : ℕ) : ∃ T : ℕ → ℕ, PEqualNP.Library.ComputableInTime
    (fun rows : List (ℕ × ℕ) => rows.flatMap er) encs
    (fun rows => [y, if (∀ r ∈ rows, r.1 * y ≤ r.2) then 1 else 0]) T := by
  obtain ⟨p, T, mT, hp⟩ := step
  have hS : Step er g 2 p T := by
    refine ⟨fun zs r R hz => ?_, mT⟩
    match zs, hz with
    | [y', acc], _ =>
      have := hp acc y' r.1 r.2 R
      simpa [encs, er, g, List.append_assoc] using this
  have hB : ∀ (rows : List (ℕ × ℕ)) i, i ≤ rows.length →
      (encs (stt g [y, 1] rows i)).length ≤ (fun _ => (encodeNat y).length + 3) (rows.flatMap er).length := by
    intro rows i _
    simp only [stt, fold_g]
    split_ifs <;> simp [encs, encodeNat, Nat.bits]
  have h := TMC.FoldMain.foldMain_time er g hS
    (fun zs r hz => by match zs, hz with | [_, _], _ => rfl)
    (fun r => by simp [er, encs, encodeNat])
    [y, 1] rfl (fun _ => (encodeNat y).length + 3) (fun _ _ _ => le_rfl) hB
  simp only [fold_g, one_mul] at h
  exact ⟨_, h⟩

end TMC.RowCheck
end


-- ==== PEqualNP.TMC.FoldIn
section

/-! # Fold with part of the state read from the input

Input: a vector `v` of `j` numbers, then a stream of records. The initial state is
`(List.ofFn v).reverse ++ c` (the vector, then constants `c`). -/

namespace TMC.FoldIn
open TMC Prog TMC.Impl TMC.Side TMC.Fold TMC.FoldMain PEqualNP.CircuitLowerBounds

def foldIn (K : ℕ) (p : BP 8) (j : ℕ) (c : List ℕ) : BP 9 :=
  .seq (.blk (pushLn (8 : Fin 9) (encs c).reverse (TMC.B.clr .done)))
    (.seq (moveN (0 : Fin 9) 8 2 j)
      (.seq (foldP K p) (.seq (moveTo (8 : Fin 9) [2]) (moveTo (2 : Fin 9) [1]))))

variable {ρ : Type} (er : ρ → List Bool) (g : List ℕ → ρ → List ℕ)

theorem foldIn_time {K j : ℕ} {p : BP 8} {T : ℕ → ℕ}
    (hp : Step er g K p T)
    (hK : ∀ zs r, zs.length = K → (g zs r).length = K) (hne : ∀ r, er r ≠ [])
    (c : List ℕ) (hc : j + c.length = K) (B : ℕ → ℕ) (mB : Monotone B)
    (hB : ∀ (v : Fin j → ℕ) (rs : List ρ) i, i ≤ rs.length →
      (encs (stt g ((List.ofFn v).reverse ++ c) rs i)).length ≤ B (encs (List.ofFn v) ++ rs.flatMap er).length) :
    PEqualNP.Library.ComputableInTime (fun q : (Fin j → ℕ) × List ρ => encs (List.ofFn q.1) ++ q.2.flatMap er)
      encs (fun q => q.2.foldl g ((List.ofFn q.1).reverse ++ c))
      (fun N => N * (T (B N + N) + 4 * B N + 16 * K + 5) + 4 * B N + 2 * N + 8 * j + 10) := by
  refine computableInTime (Γ := fun _ : Fin 9 => Bool) (σ := Option Bool) _ _ _ (foldIn K p j c) 0 1 none
    (Equiv.refl _) (Equiv.refl _) _ (fun q => ?_)
  simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS0, initS1]
  obtain ⟨v, rs⟩ := q
  simp only
  set ys := List.ofFn v
  set F := rs.flatMap er
  set N := (encs ys ++ F).length
  have hys : ys.length = j := by simp [ys]
  have hz : (ys.reverse ++ c).length = K := by simp [hys]; omega
  obtain ⟨t, ht, hr⟩ := foldP_run er g hp hK hne (ys.reverse ++ c) hz rs (B N) (fun i hi => hB v rs i hi) none
  -- prelude: constants into the store
  have h1 := Run.blk (pushLn (8 : Fin 9) (encs c).reverse (TMC.B.clr .done)) (none, S9 (encs ys ++ F) [])
  have e1 : Blk.run (pushLn (8 : Fin 9) (encs c).reverse (TMC.B.clr .done)) (none, S9 (encs ys ++ F) []) =
      (none, S9 (encs ys ++ F) (encs c)) := by
    rw [run_pushLn]; simp only [TMC.B.clr, Blk.run]; congr 1
    funext k; fin_cases k <;> simp [S9, Function.update_apply]
  rw [e1] at h1
  -- the input vector into the store
  have h2 := moveN_run (0 : Fin 9) 8 2 (by decide) (by decide) (by decide) ys F none (S9 (encs ys ++ F) (encs c))
    (by simp [S9])
  have e2 : Function.update (Function.update (S9 (encs ys ++ F) (encs c)) 0 F) 8
      (encs ys.reverse ++ S9 (encs ys ++ F) (encs c) 8) = S9 F (encs (ys.reverse ++ c)) := by
    funext k; fin_cases k <;> simp [S9, Function.update_apply, encs]
  rw [e2, hys] at h2
  -- postlude
  set Y := encs (rs.foldl g (ys.reverse ++ c))
  have h3 := moveTo_run (8 : Fin 9) [2] (by decide) (by simp) none (S9 [] Y)
  have e3 : moveToS (8 : Fin 9) [2] (S9 [] Y) = fun k : Fin 9 => if k = 2 then Y.reverse else [] := by
    funext k; fin_cases k <;> simp [moveToS, S9, Function.update_apply]
  rw [e3] at h3
  have h4 := moveTo_run (2 : Fin 9) [1] (by decide) (by simp) none (fun k : Fin 9 => if k = 2 then Y.reverse else [])
  have e4 : moveToS (2 : Fin 9) [1] (fun k : Fin 9 => if k = 2 then Y.reverse else []) =
      fun k : Fin 9 => if k = 1 then Y else [] := by
    funext k; fin_cases k <;> simp [moveToS]
  rw [e4] at h4
  refine ⟨_, ?_, Run.seq h1 (Run.seq h2 (Run.seq hr (Run.seq h3 h4)))⟩
  -- time
  have hY : Y.length ≤ B N := by
    have := hB v rs rs.length le_rfl
    rw [show stt g (ys.reverse ++ c) rs rs.length = rs.foldl g (ys.reverse ++ c) by simp [stt]] at this
    exact this
  have hrs : rs.length ≤ F.length := len_le_flatMap er hne rs
  have hFN : F.length ≤ N := by simp [N]
  have hTm : T (B N + F.length) ≤ T (B N + N) := hp.mT (by omega)
  have hmono : rs.length * (T (B N + F.length) + 4 * B N + 16 * K + 5) ≤
      N * (T (B N + N) + 4 * B N + 16 * K + 5) :=
    Nat.mul_le_mul (hrs.trans hFN) (by omega)
  have mv := move_time ys
  rw [hys] at mv
  have hyN : (encs ys).length ≤ N := by simp [N]
  have hs8 : (S9 [] Y 8).length = Y.length := by simp [S9, Function.update_apply]
  simp only [hs8, if_true, List.length_reverse]
  change t ≤ rs.length * (T (B N + F.length) + 4 * B N + 16 * K + 5) + 2 at ht
  omega

end TMC.FoldIn
end


-- ==== PEqualNP.TMC.RowCheckIn
section

/-! # Row check with the point `y` read from the input

Input: `y`, then rows `(a, d)`. Output `[y, 1]` iff `a * y ≤ d` for every row. -/

namespace TMC.RowCheckIn
open TMC Prog TMC.Impl TMC.Side TMC.Fold TMC.RowCheck PEqualNP.CircuitLowerBounds

theorem fold_ofFn (y : Fin 1 → ℕ) (rows : List (ℕ × ℕ)) :
    rows.foldl g ((List.ofFn y).reverse ++ [1]) = [y 0, if (∀ r ∈ rows, r.1 * y 0 ≤ r.2) then 1 else 0] := by
  have : (List.ofFn y).reverse ++ [1] = [y 0, 1] := by simp
  rw [this, fold_g, one_mul]

theorem rowCheckIn_time : ∃ T : ℕ → ℕ, PEqualNP.Library.ComputableInTime
    (fun q : (Fin 1 → ℕ) × List (ℕ × ℕ) => encs (List.ofFn q.1) ++ q.2.flatMap er) encs
    (fun q => [q.1 0, if (∀ r ∈ q.2, r.1 * q.1 0 ≤ r.2) then 1 else 0]) T := by
  obtain ⟨p, T, mT, hp⟩ := step
  have hS : Step er g 2 p T := by
    refine ⟨fun zs r R hz => ?_, mT⟩
    match zs, hz with
    | [y', acc], _ =>
      have := hp acc y' r.1 r.2 R
      simpa [encs, er, g, List.append_assoc] using this
  have hB : ∀ (v : Fin 1 → ℕ) (rows : List (ℕ × ℕ)) i, i ≤ rows.length →
      (encs (stt g ((List.ofFn v).reverse ++ [1]) rows i)).length ≤
        (fun N => N + 3) (encs (List.ofFn v) ++ rows.flatMap er).length := by
    intro v rows i _
    simp only [stt, fold_ofFn]
    have : (encs (List.ofFn v)).length = (encodeNat (v 0)).length := by simp [encs]
    split_ifs <;> simp [encs, encodeNat, Nat.bits] at this ⊢ <;> omega
  have h := TMC.FoldIn.foldIn_time (j := 1) er g hS
    (fun zs r hz => by match zs, hz with | [_, _], _ => rfl)
    (fun r => by simp [er, encs, encodeNat])
    [1] rfl (fun N => N + 3) (fun _ _ h => by simp only; omega) hB
  simp only [fold_ofFn] at h
  exact ⟨_, h⟩

end TMC.RowCheckIn
end


-- ==== PEqualNP.TMC.DotK
section

/-! # k-dimensional row check: `Σ a_i y_i ≤ d` on every row of a stream, `y` read from the input -/

namespace TMC.DotK
open TMC Prog TMC.Impl TMC.Side TMC.Fold TMC.StackOps TMC.RowCheck PEqualNP.CircuitLowerBounds

theorem len_bury (j : ℕ) (ws : List ℕ) (h : j < ws.length) : (buryF j ws).length = ws.length := by
  match ws, h with
  | x :: ws, h => simp only [List.length_cons] at h; simp [buryF]; omega

/-- One dot-product pass: `s :: acc :: Y ++ a :: rest ↦ (a * Y[i] + s) :: acc :: Y ++ rest`. -/
def itF (k i : ℕ) (ws : List ℕ) : List ℕ :=
  bin (fun x y => x + y) (bin (fun x y => x * y) (rollF (k + 3) (buryF (3 + i) (dupF (rollF (2 + i) ws)))))

theorem itL (k i : ℕ) (hi : i < k) : ∃ p T L, LOp p (itF k i) (fun ws => k + 3 ≤ ws.length) T L := by
  have mulL := LOp.ofBin (op := fun x y => x * y) mulImpl
  have addL := LOp.ofBin (op := fun x y => x + y) addImpl
  have s1 := (rollL (2 + i)).weaken (P' := fun ws => k + 3 ≤ ws.length) (fun ws h => by (try simp only at h ⊢); omega)
  have s2 := LOp.seq s1 dupL (fun ws h => by
    (try simp only at h ⊢); simp (disch := omega) only [len_roll]; omega)
  have s3 := LOp.seq s2 (buryL (3 + i)) (fun ws h => by
    (try simp only at h ⊢)
    have h1 : (rollF (2 + i) ws).length = ws.length := len_roll _ _ (by omega)
    rw [len_dup _ (by omega), h1]; omega)
  have s4 := LOp.seq s3 (rollL (k + 3)) (fun ws h => by
    (try simp only at h ⊢)
    have h1 : (rollF (2 + i) ws).length = ws.length := len_roll _ _ (by omega)
    have h2 : (dupF (rollF (2 + i) ws)).length = ws.length + 1 := by rw [len_dup _ (by omega), h1]
    rw [len_bury _ _ (by omega), h2]; omega)
  have s5 := LOp.seq s4 mulL (fun ws h => by
    (try simp only at h ⊢)
    have h1 : (rollF (2 + i) ws).length = ws.length := len_roll _ _ (by omega)
    have h2 : (dupF (rollF (2 + i) ws)).length = ws.length + 1 := by rw [len_dup _ (by omega), h1]
    have h3 : (buryF (3 + i) (dupF (rollF (2 + i) ws))).length = ws.length + 1 := by rw [len_bury _ _ (by omega), h2]
    rw [len_roll _ _ (by omega), h3]; omega)
  have s6 := LOp.seq s5 addL (fun ws h => by
    (try simp only at h ⊢)
    have h1 : (rollF (2 + i) ws).length = ws.length := len_roll _ _ (by omega)
    have h2 : (dupF (rollF (2 + i) ws)).length = ws.length + 1 := by rw [len_dup _ (by omega), h1]
    have h3 : (buryF (3 + i) (dupF (rollF (2 + i) ws))).length = ws.length + 1 := by rw [len_bury _ _ (by omega), h2]
    have h4 : (rollF (k + 3) (buryF (3 + i) (dupF (rollF (2 + i) ws)))).length = ws.length + 1 := by
      rw [len_roll _ _ (by omega), h3]
    rw [len_bin _ _ (by omega), h4]; omega)
  exact ⟨_, _, _, s6⟩

theorem len_itF (k i : ℕ) (hi : i < k) (ws : List ℕ) (h : k + 3 ≤ ws.length) :
    (itF k i ws).length = ws.length - 1 := by
  have h1 : (rollF (2 + i) ws).length = ws.length := len_roll _ _ (by omega)
  have h2 : (dupF (rollF (2 + i) ws)).length = ws.length + 1 := by rw [len_dup _ (by omega), h1]
  have h3 : (buryF (3 + i) (dupF (rollF (2 + i) ws))).length = ws.length + 1 := by rw [len_bury _ _ (by omega), h2]
  have h4 : (rollF (k + 3) (buryF (3 + i) (dupF (rollF (2 + i) ws)))).length = ws.length + 1 := by
    rw [len_roll _ _ (by omega), h3]
  unfold itF
  rw [len_bin _ _ (by rw [len_bin _ _ (by omega), h4]; omega), len_bin _ _ (by omega), h4]; omega

theorem itF_eq (k i s acc a : ℕ) (Y rest : List ℕ) (hY : Y.length = k) (hi : i < k) :
    itF k i (s :: acc :: (Y ++ a :: rest)) = (a * Y[i] + s) :: acc :: (Y ++ rest) := by
  have hsp : Y = Y.take i ++ Y[i] :: Y.drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i Y]
    rw [List.drop_eq_getElem_cons (by omega)]
  have l1 : (Y.take i).length = i := by simp; omega
  set Y1 := Y.take i
  set y := Y[i]
  set Y2 := Y.drop (i + 1)
  have e1 : rollF (2 + i) (s :: acc :: (Y ++ a :: rest)) = y :: ((s :: acc :: Y1) ++ (Y2 ++ a :: rest)) := by
    have := rollF_app (s :: acc :: Y1) (Y2 ++ a :: rest) y
    rw [show (s :: acc :: Y1).length = 2 + i by simp [l1]; omega] at this
    rw [← this, hsp]; simp
  have e3 : buryF (3 + i) (dupF (y :: ((s :: acc :: Y1) ++ (Y2 ++ a :: rest)))) =
      (y :: s :: acc :: Y1) ++ y :: (Y2 ++ a :: rest) := by
    have := buryF_app (y :: s :: acc :: Y1) (Y2 ++ a :: rest) y
    rw [show (y :: s :: acc :: Y1).length = 3 + i by simp [l1]; omega] at this
    rw [← this]; rfl
  have e4 : rollF (k + 3) ((y :: s :: acc :: Y1) ++ y :: (Y2 ++ a :: rest)) = a :: (y :: s :: acc :: (Y ++ rest)) := by
    have := rollF_app (y :: s :: acc :: (Y1 ++ y :: Y2)) rest a
    rw [show (y :: s :: acc :: (Y1 ++ y :: Y2)).length = k + 3 by rw [← hY, hsp]; simp] at this
    rw [show (y :: s :: acc :: Y1) ++ y :: (Y2 ++ a :: rest) = (y :: s :: acc :: (Y1 ++ y :: Y2)) ++ a :: rest by simp,
      this, hsp]; simp
  unfold itF
  rw [e1, e3, e4]; simp [bin]

def dotS (as Y : List ℕ) (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, as.getD i 0 * Y.getD i 0

def dotF (k : ℕ) : ℕ → List ℕ → List ℕ
  | 0, ws => 0 :: ws
  | n + 1, ws => itF k n (dotF k n ws)

theorem len_dotF (k : ℕ) (ws : List ℕ) (hw : ws.length = 2 * k + 2) :
    ∀ n, n ≤ k → (dotF k n ws).length = 2 * k + 3 - n
  | 0, _ => by simp [dotF, hw]
  | n + 1, h => by
    have ih := len_dotF k ws hw n (by omega)
    simp only [dotF]; rw [len_itF k n (by omega) _ (by omega), ih]; omega

theorem dotL (k : ℕ) : ∀ n, n ≤ k → ∃ p T L, LOp p (dotF k n) (fun ws => ws.length = 2 * k + 2) T L
  | 0, _ => ⟨_, _, _, (pushL 0).weaken (fun _ _ => trivial)⟩
  | n + 1, h => by
    obtain ⟨p, T, L, hp⟩ := dotL k n (by omega)
    obtain ⟨q, T', L', hq⟩ := itL k n (by omega)
    rw [show dotF k (n + 1) = fun ws => itF k n (dotF k n ws) from funext fun _ => rfl]
    exact ⟨_, _, _, LOp.seq hp hq (fun ws hw => by
      show k + 3 ≤ (dotF k n ws).length; rw [len_dotF k ws hw n (by omega)]; omega)⟩

theorem dotF_eq (k acc d : ℕ) (Y as : List ℕ) (hY : Y.length = k) (ha : as.length = k) :
    ∀ n, n ≤ k → dotF k n (acc :: (Y ++ (as ++ [d]))) = dotS as Y n :: acc :: (Y ++ (as.drop n ++ [d]))
  | 0, _ => by simp [dotF, dotS]
  | n + 1, h => by
    simp only [dotF]
    rw [dotF_eq k acc d Y as hY ha n (by omega)]
    have hd : as.drop n ++ [d] = as[n]'(by omega) :: (as.drop (n + 1) ++ [d]) := by
      have := List.drop_eq_getElem_cons (show n < as.length by omega)
      rw [this, List.cons_append]
    rw [hd, itF_eq k n _ acc _ Y _ hY (by omega)]
    congr 1
    simp only [dotS, Finset.sum_range_succ, List.getD_eq_getElem _ _ (show n < as.length by omega),
      List.getD_eq_getElem _ _ (show n < Y.length by omega)]
    ring

theorem three (ws : List ℕ) (h : 3 ≤ ws.length) : ∃ a b c Y, ws = a :: b :: c :: Y := by
  match ws, h with | a :: b :: c :: Y, _ => exact ⟨a, b, c, Y, rfl⟩

macro "pq3" : tactic => `(tactic| (intro ws h; obtain ⟨a, b, c, Y, hw⟩ := three ws h; subst hw; simp [dupF, swapF, bin]; try omega))

/-- `[1]` iff `s ≤ d`. -/
def ind (s d : ℕ) : ℕ := 1 - ((s - d) - (s - d - 1))

theorem ind_eq (s d : ℕ) : ind s d = if s ≤ d then 1 else 0 := by
  unfold ind; split_ifs with h <;> omega

/-- The step for dimension `k`: `acc :: Y ++ as ++ [d] ↦ (ind (as·Y) d * acc) :: Y`. -/
theorem stepK (k : ℕ) : ∃ (p : BP 8) (T : ℕ → ℕ), Monotone T ∧ ∀ acc d (Y as : List ℕ) R,
    Y.length = k → as.length = k → ∃ t, t ≤ T (encs (acc :: (Y ++ (as ++ [d]))) ++ R).length ∧
    Go p (encs (acc :: (Y ++ (as ++ [d]))) ++ R) (encs ((ind (dotS as Y k) d * acc) :: Y) ++ R) t := by
  have mulL := LOp.ofBin (op := fun x y => x * y) mulImpl
  have subL := LOp.ofBin (op := fun x y => x - y) subImpl
  have r1 := swapL.weaken (P' := fun ws => 3 ≤ ws.length) (fun ws h => by (try simp only at h ⊢); omega)
  have r2 := LOp.seq r1 subL (by pq3)
  have r3 := LOp.seq r2 dupL (by pq3)
  have r4 := LOp.seq r3 (pushL 1) (by pq3)
  have r5 := LOp.seq r4 swapL (by pq3)
  have r6 := LOp.seq r5 subL (by pq3)
  have r7 := LOp.seq r6 swapL (by pq3)
  have r8 := LOp.seq r7 subL (by pq3)
  have r9 := LOp.seq r8 (pushL 1) (by pq3)
  have r10 := LOp.seq r9 subL (by pq3)
  have r11 := LOp.seq r10 mulL (by pq3)
  have t1 := LOp.seq (rollL (k + 2)) r11 (fun ws h => by
    (try simp only at h ⊢); rw [len_roll _ _ h]; omega)
  obtain ⟨p1, T1, L1, h1⟩ := dotL k k le_rfl
  have all := LOp.seq h1 t1 (fun ws hw => by
    show k + 2 < (dotF k k ws).length; rw [len_dotF k ws hw k le_rfl]; omega)
  exact ⟨_, _, all.mT, fun acc d Y as R hY ha => by
    have hw : (acc :: (Y ++ (as ++ [d]))).length = 2 * k + 2 := by simp [hY, ha]; omega
    obtain ⟨t, ht, hr⟩ := all.go _ R hw
    refine ⟨t, ht, ?_⟩
    convert hr using 2
    show _ = _
    try simp only []
    rw [dotF_eq k acc d Y as hY ha k le_rfl]
    have e : dotS as Y k :: acc :: (Y ++ (as.drop k ++ [d])) = (dotS as Y k :: acc :: Y) ++ d :: [] := by
      simp [ha]
    have e2 := rollF_app (dotS as Y k :: acc :: Y) [] d
    rw [show (dotS as Y k :: acc :: Y).length = k + 2 by simp [hY]] at e2
    rw [e, e2]
    simp [dupF, swapF, bin, ind]⟩

def er (k : ℕ) (r : (Fin k → ℕ) × ℕ) : List Bool := encs (List.ofFn r.1 ++ [r.2])

def gK (k : ℕ) (zs : List ℕ) (r : (Fin k → ℕ) × ℕ) : List ℕ :=
  match zs.reverse with
  | acc :: Y => ((ind (dotS (List.ofFn r.1) Y k) r.2 * acc) :: Y).reverse
  | [] => zs

theorem dotS_ofFn (k : ℕ) (a v : Fin k → ℕ) : dotS (List.ofFn a) (List.ofFn v) k = ∑ i : Fin k, a i * v i := by
  unfold dotS
  rw [← Fin.sum_univ_eq_sum_range (fun i => (List.ofFn a).getD i 0 * (List.ofFn v).getD i 0)]
  simp

theorem fold_gK (k : ℕ) (v : Fin k → ℕ) : ∀ (rows : List ((Fin k → ℕ) × ℕ)) (acc : ℕ),
    rows.foldl (gK k) ((List.ofFn v).reverse ++ [acc]) =
      (List.ofFn v).reverse ++ [acc * if (∀ r ∈ rows, ∑ i, r.1 i * v i ≤ r.2) then 1 else 0]
  | [], acc => by simp
  | r :: rows, acc => by
    have hg : gK k ((List.ofFn v).reverse ++ [acc]) r =
        (List.ofFn v).reverse ++ [ind (∑ i, r.1 i * v i) r.2 * acc] := by
      simp [gK, dotS_ofFn]
    rw [List.foldl_cons, hg, fold_gK k v rows, ind_eq]
    have hc : (∀ r' ∈ r :: rows, ∑ i, r'.1 i * v i ≤ r'.2) ↔
        ((∑ i, r.1 i * v i ≤ r.2) ∧ ∀ r' ∈ rows, ∑ i, r'.1 i * v i ≤ r'.2) := List.forall_mem_cons
    by_cases h1 : ∑ i, r.1 i * v i ≤ r.2 <;> by_cases h2 : ∀ r ∈ rows, ∑ i, r.1 i * v i ≤ r.2
    · rw [if_pos h1, if_pos h2, if_pos (hc.2 ⟨h1, h2⟩)]; simp
    · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 (hc.1 h).2)]; simp
    · rw [if_neg h1, if_pos h2, if_neg (fun h => h1 (hc.1 h).1)]; simp
    · rw [if_neg h1, if_neg h2, if_neg (fun h => h1 (hc.1 h).1)]; simp

/-- **k-dimensional row check**: input a point `y ∈ ℕ^k` then rows `(a, d)`; output `y` (reversed)
and `1` iff `Σ a_i y_i ≤ d` for every row. One timed machine for each `k`. -/
theorem rowCheckK_time (k : ℕ) : ∃ T : ℕ → ℕ, PEqualNP.Library.ComputableInTime
    (fun q : (Fin k → ℕ) × List ((Fin k → ℕ) × ℕ) => encs (List.ofFn q.1) ++ q.2.flatMap (er k)) encs
    (fun q => (List.ofFn q.1).reverse ++ [if (∀ r ∈ q.2, ∑ i, r.1 i * q.1 i ≤ r.2) then 1 else 0]) T := by
  obtain ⟨p, T, mT, hp⟩ := stepK k
  have hS : Step (er k) (gK k) (k + 1) p T := by
    refine ⟨fun zs r R hz => ?_, mT⟩
    cases h : zs.reverse with
    | nil => have := congrArg List.length h; simp only [List.length_reverse, List.length_nil] at this; omega
    | cons acc Y =>
      have hY : Y.length = k := by have := congrArg List.length h; simp at this; omega
      obtain ⟨t, ht, hr⟩ := hp acc r.2 Y (List.ofFn r.1) R hY (by simp)
      have e1 : encs (acc :: Y) ++ er k r ++ R = encs (acc :: (Y ++ (List.ofFn r.1 ++ [r.2]))) ++ R := by
        simp [encs, er]
      have e2 : (gK k zs r).reverse = ind (dotS (List.ofFn r.1) Y k) r.2 * acc :: Y := by
        simp [gK, h]
      rw [e1, e2]; exact ⟨t, ht, hr⟩
  have hB : ∀ (v : Fin k → ℕ) (rows : List ((Fin k → ℕ) × ℕ)) i, i ≤ rows.length →
      (encs (stt (gK k) ((List.ofFn v).reverse ++ [1]) rows i)).length ≤
        (fun N => N + 3) (encs (List.ofFn v) ++ rows.flatMap (er k)).length := by
    intro v rows i _
    simp only [stt, fold_gK]
    have hr : (encs (List.ofFn v).reverse).length = (encs (List.ofFn v)).length := encs_reverse_len _
    split_ifs <;> simp [encs, encodeNat, Nat.bits, List.flatMap_append] at hr ⊢ <;> omega
  have h := TMC.FoldIn.foldIn_time (j := k) (er k) (gK k) hS
    (fun zs r hz => by
      cases h : zs.reverse with
      | nil => have := congrArg List.length h; simp only [List.length_reverse, List.length_nil] at this; omega
      | cons acc Y =>
        have := congrArg List.length h; simp at this
        simp [gK, h]; omega)
    (fun r => by simp [er, encs, encodeNat])
    [1] (by simp) (fun N => N + 3) (fun _ _ h => by simp only; omega) hB
  simp only [fold_gK, one_mul] at h
  exact ⟨_, h⟩

end TMC.DotK
end



