import PEqualNP.TMC.Add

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
