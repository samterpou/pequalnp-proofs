import PEqualNP.TMC.Loop
import PEqualNP.TMC.MoveNat
import PEqualNP.TMC.Impl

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
