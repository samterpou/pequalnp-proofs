import PEqualNP.TMC.Lib
import PEqualNP.TMC.Wrap
import PEqualNP.TMC.AddBits
import PEqualNP.Defs.CircuitLowerBounds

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
