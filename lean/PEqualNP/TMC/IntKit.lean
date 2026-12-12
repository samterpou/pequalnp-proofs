import PEqualNP.TMC.TimedNum
import PEqualNP.TMC.Fst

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
