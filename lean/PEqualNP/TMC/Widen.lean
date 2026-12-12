import PEqualNP.TMC.Lib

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
