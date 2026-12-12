import PEqualNP.TMC.MulPass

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
