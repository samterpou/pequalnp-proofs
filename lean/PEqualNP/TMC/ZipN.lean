import PEqualNP.TMC.Cmp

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
