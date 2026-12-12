import PEqualNP.TMC.Mul
import PEqualNP.TMC.Sub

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
