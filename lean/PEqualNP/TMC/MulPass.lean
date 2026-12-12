import PEqualNP.TMC.MulMath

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
