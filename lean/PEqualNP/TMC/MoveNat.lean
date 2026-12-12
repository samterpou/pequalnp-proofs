import PEqualNP.TMC.Stack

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
