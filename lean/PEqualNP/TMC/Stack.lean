import PEqualNP.TMC.Calc

/-! Stack-manipulation operations for the calculator: `dup`, `swap`, `drop`, `push k`. -/

namespace TMC.Stack
open TMC Prog TMC.Add TMC.ZipNat PEqualNP.CircuitLowerBounds

theorem enc_split (a : ℕ) (r : List Bool) : encodeNat a ++ r = pairs (Nat.bits a) ++ false :: r := by
  simp [encodeNat, pairs]

/-- `(a, r) ↦ (a, a, r)` -/
def dupP : BP 6 :=
  .seq (.blk (TMC.B.pushC 2 false (TMC.B.pushC 3 false .done))) (.seq (movePairs 0 [2, 3])
    (.seq (moveTo 0 [4]) (.seq (moveTo 4 [1]) (.seq (.blk (TMC.B.pushC 1 false .done))
      (.seq (movePairs 2 [1]) (.seq (.blk (TMC.B.pushC 1 false .done)) (movePairs 3 [1])))))))

theorem dupP_run (A r : List Bool) :
    Run dupP (none, mk (pairs A ++ false :: r) [] [] [] [] [])
      (none, mk [] (pairs A ++ false :: (pairs A ++ false :: r)) [] [] [] [])
      (1 + ((2 * A.length + 3) + ((2 * r.length + 2) + ((2 * r.length + 2) + (1 + ((2 * A.length + 3) +
        (1 + (2 * A.length + 3)))))))) := by
  have h1 := Run.blk (TMC.B.pushC 2 false (TMC.B.pushC 3 false .done) : BB 6) (none, mk (pairs A ++ false :: r) [] [] [] [] [])
  have e1 : Blk.run (TMC.B.pushC 2 false (TMC.B.pushC 3 false .done) : BB 6) (none, mk (pairs A ++ false :: r) [] [] [] [] []) =
      (none, mk (pairs A ++ false :: r) [] [false] [false] [] []) := by
    simp only [TMC.B.pushC, Blk.run]; congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e1] at h1
  have h2 := movePairs_run (0 : Fin 6) [2, 3] (by simp) (by simp) A r none (mk (pairs A ++ false :: r) [] [false] [false] [] []) (by simp [mk])
  have e2 : (fun k => if k = (0 : Fin 6) then r else if k ∈ [(2 : Fin 6), 3] then pairs A.reverse ++ mk (pairs A ++ false :: r) [] [false] [false] [] [] k
      else mk (pairs A ++ false :: r) [] [false] [false] [] [] k) =
      mk r [] (pairs A.reverse ++ [false]) (pairs A.reverse ++ [false]) [] [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e2] at h2
  have h3 := moveTo_run (0 : Fin 6) [4] (by simp) (by simp) none (mk r [] (pairs A.reverse ++ [false]) (pairs A.reverse ++ [false]) [] [])
  have e3 : moveToS (0 : Fin 6) [4] (mk r [] (pairs A.reverse ++ [false]) (pairs A.reverse ++ [false]) [] []) =
      mk [] [] (pairs A.reverse ++ [false]) (pairs A.reverse ++ [false]) r.reverse [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e3] at h3
  have h4 := moveTo_run (4 : Fin 6) [1] (by simp) (by simp) none (mk [] [] (pairs A.reverse ++ [false]) (pairs A.reverse ++ [false]) r.reverse [])
  have e4 : moveToS (4 : Fin 6) [1] (mk [] [] (pairs A.reverse ++ [false]) (pairs A.reverse ++ [false]) r.reverse []) =
      mk [] r (pairs A.reverse ++ [false]) (pairs A.reverse ++ [false]) [] [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e4] at h4
  have h5 := Run.blk (TMC.B.pushC 1 false .done : BB 6) (none, mk [] r (pairs A.reverse ++ [false]) (pairs A.reverse ++ [false]) [] [])
  have e5 : Blk.run (TMC.B.pushC 1 false .done : BB 6) (none, mk [] r (pairs A.reverse ++ [false]) (pairs A.reverse ++ [false]) [] []) =
      (none, mk [] (false :: r) (pairs A.reverse ++ [false]) (pairs A.reverse ++ [false]) [] []) := by
    simp only [TMC.B.pushC, Blk.run]; congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e5] at h5
  have h6 := movePairs_run (2 : Fin 6) [1] (by simp) (by simp) A.reverse [] none
    (mk [] (false :: r) (pairs A.reverse ++ [false]) (pairs A.reverse ++ [false]) [] []) (by simp [mk])
  have e6 : (fun k => if k = (2 : Fin 6) then ([] : List Bool) else if k ∈ [(1 : Fin 6)] then
      pairs A.reverse.reverse ++ mk [] (false :: r) (pairs A.reverse ++ [false]) (pairs A.reverse ++ [false]) [] [] k
      else mk [] (false :: r) (pairs A.reverse ++ [false]) (pairs A.reverse ++ [false]) [] [] k) =
      mk [] (pairs A ++ false :: r) [] (pairs A.reverse ++ [false]) [] [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e6] at h6
  have h7 := Run.blk (TMC.B.pushC 1 false .done : BB 6) (none, mk [] (pairs A ++ false :: r) [] (pairs A.reverse ++ [false]) [] [])
  have e7 : Blk.run (TMC.B.pushC 1 false .done : BB 6) (none, mk [] (pairs A ++ false :: r) [] (pairs A.reverse ++ [false]) [] []) =
      (none, mk [] (false :: (pairs A ++ false :: r)) [] (pairs A.reverse ++ [false]) [] []) := by
    simp only [TMC.B.pushC, Blk.run]; congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e7] at h7
  have h8 := movePairs_run (3 : Fin 6) [1] (by simp) (by simp) A.reverse [] none
    (mk [] (false :: (pairs A ++ false :: r)) [] (pairs A.reverse ++ [false]) [] []) (by simp [mk])
  have e8 : (fun k => if k = (3 : Fin 6) then ([] : List Bool) else if k ∈ [(1 : Fin 6)] then
      pairs A.reverse.reverse ++ mk [] (false :: (pairs A ++ false :: r)) [] (pairs A.reverse ++ [false]) [] [] k
      else mk [] (false :: (pairs A ++ false :: r)) [] (pairs A.reverse ++ [false]) [] [] k) =
      mk [] (pairs A ++ false :: (pairs A ++ false :: r)) [] [] [] [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e8] at h8
  have h3' := h3; have h4' := h4
  simp only [mk, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one, Matrix.head_cons,
    List.length_reverse] at h3' h4'
  exact Run.seq h1 (Run.seq h2 (Run.retime (Run.seq h3 (Run.seq h4 (Run.seq h5 (Run.seq h6 (Run.seq h7 h8)))))
    (by simp [mk])))

theorem dupR_polyTime : PEqualNP.Library.ComputableInPolyTime
    (fun p : ℕ × List Bool => encodeNat p.1 ++ p.2)
    (fun q : ℕ × ℕ × List Bool => encodeNat q.1 ++ encodeNat q.2.1 ++ q.2.2) (fun p => (p.1, p.1, p.2)) := by
  refine computableInPolyTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ dupP 0 1 none
    (Equiv.refl _) (Equiv.refl _) (Polynomial.C 10 * Polynomial.X + Polynomial.C 20) (fun p => ?_)
  have hr := dupP_run (Nat.bits p.1) p.2
  simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1, List.append_assoc]
  rw [enc_split, enc_split]
  refine ⟨_, ?_, hr⟩
  simp [encodeNat]
  have h1 : (pairs (Nat.bits p.1)).length = 2 * (Nat.bits p.1).length := length_pairs _
  simp [pairs] at h1
  omega

/-- `dupR_polyTime` with its step bound kept explicit. -/
theorem dupR_time : PEqualNP.Library.ComputableInTime
    (fun p : ℕ × List Bool => encodeNat p.1 ++ p.2)
    (fun q : ℕ × ℕ × List Bool => encodeNat q.1 ++ encodeNat q.2.1 ++ q.2.2) (fun p => (p.1, p.1, p.2)) (fun n => 10 * n + 20) := by
  refine computableInTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ dupP 0 1 none
    (Equiv.refl _) (Equiv.refl _) (fun n => 10 * n + 20) (fun p => ?_)
  have hr := dupP_run (Nat.bits p.1) p.2
  simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1, List.append_assoc]
  rw [enc_split, enc_split]
  refine ⟨_, ?_, hr⟩
  simp [encodeNat]
  have h1 : (pairs (Nat.bits p.1)).length = 2 * (Nat.bits p.1).length := length_pairs _
  simp [pairs] at h1
  omega

/-- `(a, b, r) ↦ (b, a, r)` -/
def swapP : BP 6 :=
  .seq (.blk (TMC.B.pushC 2 false (TMC.B.pushC 3 false .done))) (.seq (movePairs 0 [2]) (.seq (movePairs 0 [3])
    (.seq (moveTo 0 [4]) (.seq (moveTo 4 [1]) (.seq (.blk (TMC.B.pushC 1 false .done))
      (.seq (movePairs 2 [1]) (.seq (.blk (TMC.B.pushC 1 false .done)) (movePairs 3 [1]))))))))

theorem swapP_run (A B r : List Bool) :
    ∃ t, t ≤ 4 * A.length + 4 * B.length + 4 * r.length + 20 ∧
    Run swapP (none, mk (pairs A ++ false :: (pairs B ++ false :: r)) [] [] [] [] [])
      (none, mk [] (pairs B ++ false :: (pairs A ++ false :: r)) [] [] [] []) t := by
  have h1 := Run.blk (TMC.B.pushC 2 false (TMC.B.pushC 3 false .done) : BB 6) (none, mk (pairs A ++ false :: (pairs B ++ false :: r)) [] [] [] [] [])
  have e1 : Blk.run (TMC.B.pushC 2 false (TMC.B.pushC 3 false .done) : BB 6) (none, mk (pairs A ++ false :: (pairs B ++ false :: r)) [] [] [] [] []) =
      (none, mk (pairs A ++ false :: (pairs B ++ false :: r)) [] [false] [false] [] []) := by
    simp only [TMC.B.pushC, Blk.run]; congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e1] at h1
  have h2 := movePairs_run (0 : Fin 6) [2] (by simp) (by simp) A (pairs B ++ false :: r) none
    (mk (pairs A ++ false :: (pairs B ++ false :: r)) [] [false] [false] [] []) (by simp [mk])
  have e2 : (fun k => if k = (0 : Fin 6) then pairs B ++ false :: r else if k ∈ [(2 : Fin 6)] then
      pairs A.reverse ++ mk (pairs A ++ false :: (pairs B ++ false :: r)) [] [false] [false] [] [] k
      else mk (pairs A ++ false :: (pairs B ++ false :: r)) [] [false] [false] [] [] k) =
      mk (pairs B ++ false :: r) [] (pairs A.reverse ++ [false]) [false] [] [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e2] at h2
  have h3 := movePairs_run (0 : Fin 6) [3] (by simp) (by simp) B r none
    (mk (pairs B ++ false :: r) [] (pairs A.reverse ++ [false]) [false] [] []) (by simp [mk])
  have e3 : (fun k => if k = (0 : Fin 6) then r else if k ∈ [(3 : Fin 6)] then
      pairs B.reverse ++ mk (pairs B ++ false :: r) [] (pairs A.reverse ++ [false]) [false] [] [] k
      else mk (pairs B ++ false :: r) [] (pairs A.reverse ++ [false]) [false] [] [] k) =
      mk r [] (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) [] [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e3] at h3
  have h4 := moveTo_run (0 : Fin 6) [4] (by simp) (by simp) none (mk r [] (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) [] [])
  have e4 : moveToS (0 : Fin 6) [4] (mk r [] (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) [] []) =
      mk [] [] (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) r.reverse [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e4] at h4
  have h5 := moveTo_run (4 : Fin 6) [1] (by simp) (by simp) none (mk [] [] (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) r.reverse [])
  have e5 : moveToS (4 : Fin 6) [1] (mk [] [] (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) r.reverse []) =
      mk [] r (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) [] [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e5] at h5
  have h6 := Run.blk (TMC.B.pushC 1 false .done : BB 6) (none, mk [] r (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) [] [])
  have e6 : Blk.run (TMC.B.pushC 1 false .done : BB 6) (none, mk [] r (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) [] []) =
      (none, mk [] (false :: r) (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) [] []) := by
    simp only [TMC.B.pushC, Blk.run]; congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e6] at h6
  have h7 := movePairs_run (2 : Fin 6) [1] (by simp) (by simp) A.reverse [] none
    (mk [] (false :: r) (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) [] []) (by simp [mk])
  have e7 : (fun k => if k = (2 : Fin 6) then ([] : List Bool) else if k ∈ [(1 : Fin 6)] then
      pairs A.reverse.reverse ++ mk [] (false :: r) (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) [] [] k
      else mk [] (false :: r) (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) [] [] k) =
      mk [] (pairs A ++ false :: r) [] (pairs B.reverse ++ [false]) [] [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e7] at h7
  have h8 := Run.blk (TMC.B.pushC 1 false .done : BB 6) (none, mk [] (pairs A ++ false :: r) [] (pairs B.reverse ++ [false]) [] [])
  have e8 : Blk.run (TMC.B.pushC 1 false .done : BB 6) (none, mk [] (pairs A ++ false :: r) [] (pairs B.reverse ++ [false]) [] []) =
      (none, mk [] (false :: (pairs A ++ false :: r)) [] (pairs B.reverse ++ [false]) [] []) := by
    simp only [TMC.B.pushC, Blk.run]; congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e8] at h8
  have h9 := movePairs_run (3 : Fin 6) [1] (by simp) (by simp) B.reverse [] none
    (mk [] (false :: (pairs A ++ false :: r)) [] (pairs B.reverse ++ [false]) [] []) (by simp [mk])
  have e9 : (fun k => if k = (3 : Fin 6) then ([] : List Bool) else if k ∈ [(1 : Fin 6)] then
      pairs B.reverse.reverse ++ mk [] (false :: (pairs A ++ false :: r)) [] (pairs B.reverse ++ [false]) [] [] k
      else mk [] (false :: (pairs A ++ false :: r)) [] (pairs B.reverse ++ [false]) [] [] k) =
      mk [] (pairs B ++ false :: (pairs A ++ false :: r)) [] [] [] [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e9] at h9
  refine ⟨_, ?_, Run.seq h1 (Run.seq h2 (Run.seq h3 (Run.seq h4 (Run.seq h5 (Run.seq h6 (Run.seq h7 (Run.seq h8 h9)))))))⟩
  simp [mk]
  omega

theorem swapR_polyTime : PEqualNP.Library.ComputableInPolyTime
    (fun p : ℕ × ℕ × List Bool => encodeNat p.1 ++ encodeNat p.2.1 ++ p.2.2)
    (fun q : ℕ × ℕ × List Bool => encodeNat q.1 ++ encodeNat q.2.1 ++ q.2.2) (fun p => (p.2.1, p.1, p.2.2)) := by
  refine computableInPolyTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ swapP 0 1 none
    (Equiv.refl _) (Equiv.refl _) (Polynomial.C 10 * Polynomial.X + Polynomial.C 30) (fun p => ?_)
  obtain ⟨t, ht, hr⟩ := swapP_run (Nat.bits p.1) (Nat.bits p.2.1) p.2.2
  simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1, List.append_assoc]
  rw [enc_split, enc_split, enc_split, enc_split]
  refine ⟨_, ?_, hr⟩
  simp [encodeNat]
  have h1 : (pairs (Nat.bits p.1)).length = 2 * (Nat.bits p.1).length := length_pairs _
  have h2 : (pairs (Nat.bits p.2.1)).length = 2 * (Nat.bits p.2.1).length := length_pairs _
  simp [pairs] at h1 h2
  omega

/-- `swapR_polyTime` with its step bound kept explicit. -/
theorem swapR_time : PEqualNP.Library.ComputableInTime
    (fun p : ℕ × ℕ × List Bool => encodeNat p.1 ++ encodeNat p.2.1 ++ p.2.2)
    (fun q : ℕ × ℕ × List Bool => encodeNat q.1 ++ encodeNat q.2.1 ++ q.2.2) (fun p => (p.2.1, p.1, p.2.2)) (fun n => 10 * n + 30) := by
  refine computableInTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ swapP 0 1 none
    (Equiv.refl _) (Equiv.refl _) (fun n => 10 * n + 30) (fun p => ?_)
  obtain ⟨t, ht, hr⟩ := swapP_run (Nat.bits p.1) (Nat.bits p.2.1) p.2.2
  simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1, List.append_assoc]
  rw [enc_split, enc_split, enc_split, enc_split]
  refine ⟨_, ?_, hr⟩
  simp [encodeNat]
  have h1 : (pairs (Nat.bits p.1)).length = 2 * (Nat.bits p.1).length := length_pairs _
  have h2 : (pairs (Nat.bits p.2.1)).length = 2 * (Nat.bits p.2.1).length := length_pairs _
  simp [pairs] at h1 h2
  omega

/-- `(a, r) ↦ r` -/
def dropP : BP 6 := .seq (movePairs 0 []) (.seq (moveTo 0 [2]) (moveTo 2 [1]))

theorem dropR_polyTime : PEqualNP.Library.ComputableInPolyTime
    (fun p : ℕ × List Bool => encodeNat p.1 ++ p.2) (fun r : List Bool => r) (fun p => p.2) := by
  refine computableInPolyTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ dropP 0 1 none
    (Equiv.refl _) (Equiv.refl _) (Polynomial.C 10 * Polynomial.X + Polynomial.C 20) (fun p => ?_)
  have h1 := movePairs_run (0 : Fin 6) [] (by simp) (by simp) (Nat.bits p.1) p.2 none
    (mk (pairs (Nat.bits p.1) ++ false :: p.2) [] [] [] [] []) (by simp [mk])
  have e1 : (fun k => if k = (0 : Fin 6) then p.2 else if k ∈ ([] : List (Fin 6)) then
      pairs (Nat.bits p.1).reverse ++ mk (pairs (Nat.bits p.1) ++ false :: p.2) [] [] [] [] [] k
      else mk (pairs (Nat.bits p.1) ++ false :: p.2) [] [] [] [] [] k) = mk p.2 [] [] [] [] [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e1] at h1
  have h2 := moveTo_run (0 : Fin 6) [2] (by simp) (by simp) none (mk p.2 [] [] [] [] [])
  have e2 : moveToS (0 : Fin 6) [2] (mk p.2 [] [] [] [] []) = mk [] [] p.2.reverse [] [] [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e2] at h2
  have h3 := moveTo_run (2 : Fin 6) [1] (by simp) (by simp) none (mk [] [] p.2.reverse [] [] [])
  have e3 : moveToS (2 : Fin 6) [1] (mk [] [] p.2.reverse [] [] []) = mk [] p.2 [] [] [] [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e3] at h3
  simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1]
  rw [enc_split]
  refine ⟨_, ?_, Run.seq h1 (Run.seq h2 h3)⟩
  simp [mk]
  have h1 : (pairs (Nat.bits p.1)).length = 2 * (Nat.bits p.1).length := length_pairs _
  simp [pairs] at h1 ⊢
  omega

/-- `dropR_polyTime` with its step bound kept explicit. -/
theorem dropR_time : PEqualNP.Library.ComputableInTime
    (fun p : ℕ × List Bool => encodeNat p.1 ++ p.2) (fun r : List Bool => r) (fun p => p.2) (fun n => 10 * n + 20) := by
  refine computableInTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ dropP 0 1 none
    (Equiv.refl _) (Equiv.refl _) (fun n => 10 * n + 20) (fun p => ?_)
  have h1 := movePairs_run (0 : Fin 6) [] (by simp) (by simp) (Nat.bits p.1) p.2 none
    (mk (pairs (Nat.bits p.1) ++ false :: p.2) [] [] [] [] []) (by simp [mk])
  have e1 : (fun k => if k = (0 : Fin 6) then p.2 else if k ∈ ([] : List (Fin 6)) then
      pairs (Nat.bits p.1).reverse ++ mk (pairs (Nat.bits p.1) ++ false :: p.2) [] [] [] [] [] k
      else mk (pairs (Nat.bits p.1) ++ false :: p.2) [] [] [] [] [] k) = mk p.2 [] [] [] [] [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e1] at h1
  have h2 := moveTo_run (0 : Fin 6) [2] (by simp) (by simp) none (mk p.2 [] [] [] [] [])
  have e2 : moveToS (0 : Fin 6) [2] (mk p.2 [] [] [] [] []) = mk [] [] p.2.reverse [] [] [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e2] at h2
  have h3 := moveTo_run (2 : Fin 6) [1] (by simp) (by simp) none (mk [] [] p.2.reverse [] [] [])
  have e3 : moveToS (2 : Fin 6) [1] (mk [] [] p.2.reverse [] [] []) = mk [] p.2 [] [] [] [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e3] at h3
  simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1]
  rw [enc_split]
  refine ⟨_, ?_, Run.seq h1 (Run.seq h2 h3)⟩
  simp [mk]
  have h1 : (pairs (Nat.bits p.1)).length = 2 * (Nat.bits p.1).length := length_pairs _
  simp [pairs] at h1 ⊢
  omega

/-- `r ↦ (k, r)` -/
def pushP (k : ℕ) : BP 6 := .seq (moveTo 0 [2]) (.seq (moveTo 2 [1]) (.blk (pushL 1 (encodeNat k).reverse .done)))

theorem pushR_polyTime (k : ℕ) : PEqualNP.Library.ComputableInPolyTime
    (fun r : List Bool => r) (fun q : ℕ × List Bool => encodeNat q.1 ++ q.2) (fun r => (k, r)) := by
  refine computableInPolyTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ (pushP k) 0 1 none
    (Equiv.refl _) (Equiv.refl _) (Polynomial.C 10 * Polynomial.X + Polynomial.C 10) (fun r => ?_)
  have h1 := moveTo_run (0 : Fin 6) [2] (by simp) (by simp) none (mk r [] [] [] [] [])
  have e1 : moveToS (0 : Fin 6) [2] (mk r [] [] [] [] []) = mk [] [] r.reverse [] [] [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e1] at h1
  have h2 := moveTo_run (2 : Fin 6) [1] (by simp) (by simp) none (mk [] [] r.reverse [] [] [])
  have e2 : moveToS (2 : Fin 6) [1] (mk [] [] r.reverse [] [] []) = mk [] r [] [] [] [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e2] at h2
  have h3 := Run.blk (pushL 1 (encodeNat k).reverse .done) (none, mk [] r [] [] [] [])
  rw [run_pushL] at h3
  have e3 : Blk.run (Blk.done : BB 6) ((none : Option Bool), Function.update (mk [] r [] [] [] []) 1 ((encodeNat k).reverse.reverse ++ mk [] r [] [] [] [] 1)) =
      (none, mk [] (encodeNat k ++ r) [] [] [] []) := by
    simp only [Blk.run]; congr 1; funext j; fin_cases j <;> simp [mk, Function.update_apply]
  rw [e3] at h3
  simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1]
  refine ⟨_, ?_, Run.seq h1 (Run.seq h2 h3)⟩
  simp [mk]
  omega

/-- `pushR_polyTime` with its step bound kept explicit. -/
theorem pushR_time (k : ℕ) : PEqualNP.Library.ComputableInTime
    (fun r : List Bool => r) (fun q : ℕ × List Bool => encodeNat q.1 ++ q.2) (fun r => (k, r)) (fun n => 10 * n + 10) := by
  refine computableInTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ (pushP k) 0 1 none
    (Equiv.refl _) (Equiv.refl _) (fun n => 10 * n + 10) (fun r => ?_)
  have h1 := moveTo_run (0 : Fin 6) [2] (by simp) (by simp) none (mk r [] [] [] [] [])
  have e1 : moveToS (0 : Fin 6) [2] (mk r [] [] [] [] []) = mk [] [] r.reverse [] [] [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e1] at h1
  have h2 := moveTo_run (2 : Fin 6) [1] (by simp) (by simp) none (mk [] [] r.reverse [] [] [])
  have e2 : moveToS (2 : Fin 6) [1] (mk [] [] r.reverse [] [] []) = mk [] r [] [] [] [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e2] at h2
  have h3 := Run.blk (pushL 1 (encodeNat k).reverse .done) (none, mk [] r [] [] [] [])
  rw [run_pushL] at h3
  have e3 : Blk.run (Blk.done : BB 6) ((none : Option Bool), Function.update (mk [] r [] [] [] []) 1 ((encodeNat k).reverse.reverse ++ mk [] r [] [] [] [] 1)) =
      (none, mk [] (encodeNat k ++ r) [] [] [] []) := by
    simp only [Blk.run]; congr 1; funext j; fin_cases j <;> simp [mk, Function.update_apply]
  rw [e3] at h3
  simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1]
  refine ⟨_, ?_, Run.seq h1 (Run.seq h2 h3)⟩
  simp [mk]
  omega

def rotP : BP 6 :=
  (.seq (.blk (TMC.B.pushC 2 false (TMC.B.pushC 3 false (TMC.B.pushC 4 false .done)) : BB 6)) (.seq (movePairs 0 [2]) (.seq (movePairs 0 [3]) (.seq (movePairs 0 [4]) (.seq (moveTo 0 [5]) (.seq (moveTo 5 [1]) (.seq (.blk (TMC.B.pushC 1 false .done : BB 6)) (.seq (movePairs 2 [1]) (.seq (.blk (TMC.B.pushC 1 false .done : BB 6)) (.seq (movePairs 4 [1]) (.seq (.blk (TMC.B.pushC 1 false .done : BB 6)) (movePairs 3 [1]))))))))))))

theorem rotP_run (A B C r : List Bool) :
    ∃ t, t ≤ 4 * A.length + 4 * B.length + 4 * C.length + 4 * r.length + 30 ∧
    Run rotP (none, mk (pairs A ++ (false :: (pairs B ++ (false :: (pairs C ++ (false :: r)))))) [] [] [] [] [])
      (none, mk [] (pairs B ++ (false :: (pairs C ++ (false :: (pairs A ++ (false :: r)))))) [] [] [] []) t := by
  have h1 := Run.blk (TMC.B.pushC 2 false (TMC.B.pushC 3 false (TMC.B.pushC 4 false .done)) : BB 6) (none, mk (pairs A ++ (false :: (pairs B ++ (false :: (pairs C ++ (false :: r)))))) [] [] [] [] [])
  have e1 : Blk.run (TMC.B.pushC 2 false (TMC.B.pushC 3 false (TMC.B.pushC 4 false .done)) : BB 6) (none, mk (pairs A ++ (false :: (pairs B ++ (false :: (pairs C ++ (false :: r)))))) [] [] [] [] []) = (none, mk (pairs A ++ (false :: (pairs B ++ (false :: (pairs C ++ (false :: r)))))) [] [false] [false] [false] []) := by
    simp only [TMC.B.pushC, Blk.run]; congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e1] at h1
  have h2 := movePairs_run (0 : Fin 6) [2] (by simp) (by simp) A (pairs B ++ (false :: (pairs C ++ (false :: r)))) none (mk (pairs A ++ (false :: (pairs B ++ (false :: (pairs C ++ (false :: r)))))) [] [false] [false] [false] []) (by simp [mk])
  have e2 : (fun k => if k = (0 : Fin 6) then (pairs B ++ (false :: (pairs C ++ (false :: r)))) else if k ∈ [(2 : Fin 6)] then pairs A.reverse ++ (mk (pairs A ++ (false :: (pairs B ++ (false :: (pairs C ++ (false :: r)))))) [] [false] [false] [false] []) k else (mk (pairs A ++ (false :: (pairs B ++ (false :: (pairs C ++ (false :: r)))))) [] [false] [false] [false] []) k) = mk (pairs B ++ (false :: (pairs C ++ (false :: r)))) [] (pairs A.reverse ++ [false]) [false] [false] [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e2] at h2
  have h3 := movePairs_run (0 : Fin 6) [3] (by simp) (by simp) B (pairs C ++ (false :: r)) none (mk (pairs B ++ (false :: (pairs C ++ (false :: r)))) [] (pairs A.reverse ++ [false]) [false] [false] []) (by simp [mk])
  have e3 : (fun k => if k = (0 : Fin 6) then (pairs C ++ (false :: r)) else if k ∈ [(3 : Fin 6)] then pairs B.reverse ++ (mk (pairs B ++ (false :: (pairs C ++ (false :: r)))) [] (pairs A.reverse ++ [false]) [false] [false] []) k else (mk (pairs B ++ (false :: (pairs C ++ (false :: r)))) [] (pairs A.reverse ++ [false]) [false] [false] []) k) = mk (pairs C ++ (false :: r)) [] (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) [false] [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e3] at h3
  have h4 := movePairs_run (0 : Fin 6) [4] (by simp) (by simp) C r none (mk (pairs C ++ (false :: r)) [] (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) [false] []) (by simp [mk])
  have e4 : (fun k => if k = (0 : Fin 6) then r else if k ∈ [(4 : Fin 6)] then pairs C.reverse ++ (mk (pairs C ++ (false :: r)) [] (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) [false] []) k else (mk (pairs C ++ (false :: r)) [] (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) [false] []) k) = mk r [] (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) (pairs C.reverse ++ [false]) [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e4] at h4
  have h5 := moveTo_run (0 : Fin 6) [5] (by simp) (by simp) none (mk r [] (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) (pairs C.reverse ++ [false]) [])
  have e5 : moveToS (0 : Fin 6) [5] (mk r [] (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) (pairs C.reverse ++ [false]) []) = mk [] [] (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) (pairs C.reverse ++ [false]) r.reverse := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e5] at h5
  have h6 := moveTo_run (5 : Fin 6) [1] (by simp) (by simp) none (mk [] [] (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) (pairs C.reverse ++ [false]) r.reverse)
  have e6 : moveToS (5 : Fin 6) [1] (mk [] [] (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) (pairs C.reverse ++ [false]) r.reverse) = mk [] r (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) (pairs C.reverse ++ [false]) [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e6] at h6
  have h7 := Run.blk (TMC.B.pushC 1 false .done : BB 6) (none, mk [] r (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) (pairs C.reverse ++ [false]) [])
  have e7 : Blk.run (TMC.B.pushC 1 false .done : BB 6) (none, mk [] r (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) (pairs C.reverse ++ [false]) []) = (none, mk [] (false :: r) (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) (pairs C.reverse ++ [false]) []) := by
    simp only [TMC.B.pushC, Blk.run]; congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e7] at h7
  have h8 := movePairs_run (2 : Fin 6) [1] (by simp) (by simp) A.reverse [] none (mk [] (false :: r) (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) (pairs C.reverse ++ [false]) []) (by simp [mk])
  have e8 : (fun k => if k = (2 : Fin 6) then [] else if k ∈ [(1 : Fin 6)] then pairs A.reverse.reverse ++ (mk [] (false :: r) (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) (pairs C.reverse ++ [false]) []) k else (mk [] (false :: r) (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) (pairs C.reverse ++ [false]) []) k) = mk [] (pairs A ++ (false :: r)) [] (pairs B.reverse ++ [false]) (pairs C.reverse ++ [false]) [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e8] at h8
  have h9 := Run.blk (TMC.B.pushC 1 false .done : BB 6) (none, mk [] (pairs A ++ (false :: r)) [] (pairs B.reverse ++ [false]) (pairs C.reverse ++ [false]) [])
  have e9 : Blk.run (TMC.B.pushC 1 false .done : BB 6) (none, mk [] (pairs A ++ (false :: r)) [] (pairs B.reverse ++ [false]) (pairs C.reverse ++ [false]) []) = (none, mk [] (false :: (pairs A ++ (false :: r))) [] (pairs B.reverse ++ [false]) (pairs C.reverse ++ [false]) []) := by
    simp only [TMC.B.pushC, Blk.run]; congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e9] at h9
  have h10 := movePairs_run (4 : Fin 6) [1] (by simp) (by simp) C.reverse [] none (mk [] (false :: (pairs A ++ (false :: r))) [] (pairs B.reverse ++ [false]) (pairs C.reverse ++ [false]) []) (by simp [mk])
  have e10 : (fun k => if k = (4 : Fin 6) then [] else if k ∈ [(1 : Fin 6)] then pairs C.reverse.reverse ++ (mk [] (false :: (pairs A ++ (false :: r))) [] (pairs B.reverse ++ [false]) (pairs C.reverse ++ [false]) []) k else (mk [] (false :: (pairs A ++ (false :: r))) [] (pairs B.reverse ++ [false]) (pairs C.reverse ++ [false]) []) k) = mk [] (pairs C ++ (false :: (pairs A ++ (false :: r)))) [] (pairs B.reverse ++ [false]) [] [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e10] at h10
  have h11 := Run.blk (TMC.B.pushC 1 false .done : BB 6) (none, mk [] (pairs C ++ (false :: (pairs A ++ (false :: r)))) [] (pairs B.reverse ++ [false]) [] [])
  have e11 : Blk.run (TMC.B.pushC 1 false .done : BB 6) (none, mk [] (pairs C ++ (false :: (pairs A ++ (false :: r)))) [] (pairs B.reverse ++ [false]) [] []) = (none, mk [] (false :: (pairs C ++ (false :: (pairs A ++ (false :: r))))) [] (pairs B.reverse ++ [false]) [] []) := by
    simp only [TMC.B.pushC, Blk.run]; congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e11] at h11
  have h12 := movePairs_run (3 : Fin 6) [1] (by simp) (by simp) B.reverse [] none (mk [] (false :: (pairs C ++ (false :: (pairs A ++ (false :: r))))) [] (pairs B.reverse ++ [false]) [] []) (by simp [mk])
  have e12 : (fun k => if k = (3 : Fin 6) then [] else if k ∈ [(1 : Fin 6)] then pairs B.reverse.reverse ++ (mk [] (false :: (pairs C ++ (false :: (pairs A ++ (false :: r))))) [] (pairs B.reverse ++ [false]) [] []) k else (mk [] (false :: (pairs C ++ (false :: (pairs A ++ (false :: r))))) [] (pairs B.reverse ++ [false]) [] []) k) = mk [] (pairs B ++ (false :: (pairs C ++ (false :: (pairs A ++ (false :: r)))))) [] [] [] [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e12] at h12
  refine ⟨_, ?_, (Run.seq h1 (Run.seq h2 (Run.seq h3 (Run.seq h4 (Run.seq h5 (Run.seq h6 (Run.seq h7 (Run.seq h8 (Run.seq h9 (Run.seq h10 (Run.seq h11 h12)))))))))))⟩
  simp [mk]
  omega


/-- `(a, b, c, r) ↦ (b, c, a, r)` -/
theorem rotR_polyTime : PEqualNP.Library.ComputableInPolyTime
    (fun p : ℕ × ℕ × ℕ × List Bool => encodeNat p.1 ++ encodeNat p.2.1 ++ encodeNat p.2.2.1 ++ p.2.2.2)
    (fun q : ℕ × ℕ × ℕ × List Bool => encodeNat q.1 ++ encodeNat q.2.1 ++ encodeNat q.2.2.1 ++ q.2.2.2)
    (fun p => (p.2.1, p.2.2.1, p.1, p.2.2.2)) := by
  refine computableInPolyTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ rotP 0 1 none
    (Equiv.refl _) (Equiv.refl _) (Polynomial.C 10 * Polynomial.X + Polynomial.C 40) (fun p => ?_)
  obtain ⟨t, ht, hr⟩ := rotP_run (Nat.bits p.1) (Nat.bits p.2.1) (Nat.bits p.2.2.1) p.2.2.2
  simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1, List.append_assoc]
  rw [enc_split, enc_split, enc_split, enc_split, enc_split, enc_split]
  refine ⟨_, ?_, hr⟩
  simp [encodeNat]
  have h1 : (pairs (Nat.bits p.1)).length = 2 * (Nat.bits p.1).length := length_pairs _
  have h2 : (pairs (Nat.bits p.2.1)).length = 2 * (Nat.bits p.2.1).length := length_pairs _
  have h3 : (pairs (Nat.bits p.2.2.1)).length = 2 * (Nat.bits p.2.2.1).length := length_pairs _
  simp [pairs] at h1 h2 h3
  omega

/-- `rotR_polyTime` with its step bound kept explicit. -/
theorem rotR_time : PEqualNP.Library.ComputableInTime
    (fun p : ℕ × ℕ × ℕ × List Bool => encodeNat p.1 ++ encodeNat p.2.1 ++ encodeNat p.2.2.1 ++ p.2.2.2)
    (fun q : ℕ × ℕ × ℕ × List Bool => encodeNat q.1 ++ encodeNat q.2.1 ++ encodeNat q.2.2.1 ++ q.2.2.2)
    (fun p => (p.2.1, p.2.2.1, p.1, p.2.2.2)) (fun n => 10 * n + 40) := by
  refine computableInTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ rotP 0 1 none
    (Equiv.refl _) (Equiv.refl _) (fun n => 10 * n + 40) (fun p => ?_)
  obtain ⟨t, ht, hr⟩ := rotP_run (Nat.bits p.1) (Nat.bits p.2.1) (Nat.bits p.2.2.1) p.2.2.2
  simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1, List.append_assoc]
  rw [enc_split, enc_split, enc_split, enc_split, enc_split, enc_split]
  refine ⟨_, ?_, hr⟩
  simp [encodeNat]
  have h1 : (pairs (Nat.bits p.1)).length = 2 * (Nat.bits p.1).length := length_pairs _
  have h2 : (pairs (Nat.bits p.2.1)).length = 2 * (Nat.bits p.2.1).length := length_pairs _
  have h3 : (pairs (Nat.bits p.2.2.1)).length = 2 * (Nat.bits p.2.2.1).length := length_pairs _
  simp [pairs] at h1 h2 h3
  omega

def overP : BP 6 :=
  (.seq (.blk (TMC.B.pushC 2 false .done : BB 6)) (.seq (movePairs 0 [2]) (.seq (.blk (TMC.B.pushC 3 false (TMC.B.pushC 4 false .done) : BB 6)) (.seq (movePairs 0 [3, 4]) (.seq (moveTo 0 [5]) (.seq (moveTo 5 [1]) (.seq (.blk (TMC.B.pushC 1 false .done : BB 6)) (.seq (movePairs 4 [1]) (.seq (.blk (TMC.B.pushC 1 false .done : BB 6)) (.seq (movePairs 2 [1]) (.seq (.blk (TMC.B.pushC 1 false .done : BB 6)) (movePairs 3 [1]))))))))))))

theorem overP_run (A B r : List Bool) :
    ∃ t, t ≤ 4 * A.length + 6 * B.length + 4 * r.length + 30 ∧
    Run overP (none, mk (pairs A ++ (false :: (pairs B ++ (false :: r)))) [] [] [] [] [])
      (none, mk [] (pairs B ++ (false :: (pairs A ++ (false :: (pairs B ++ (false :: r)))))) [] [] [] []) t := by
  have h1 := Run.blk (TMC.B.pushC 2 false .done : BB 6) (none, mk (pairs A ++ (false :: (pairs B ++ (false :: r)))) [] [] [] [] [])
  have e1 : Blk.run (TMC.B.pushC 2 false .done : BB 6) (none, mk (pairs A ++ (false :: (pairs B ++ (false :: r)))) [] [] [] [] []) = (none, mk (pairs A ++ (false :: (pairs B ++ (false :: r)))) [] [false] [] [] []) := by
    simp only [TMC.B.pushC, Blk.run]; congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e1] at h1
  have h2 := movePairs_run (0 : Fin 6) [2] (by simp) (by simp) A (pairs B ++ (false :: r)) none (mk (pairs A ++ (false :: (pairs B ++ (false :: r)))) [] [false] [] [] []) (by simp [mk])
  have e2 : (fun k => if k = (0 : Fin 6) then (pairs B ++ (false :: r)) else if k ∈ [(2 : Fin 6)] then pairs A.reverse ++ (mk (pairs A ++ (false :: (pairs B ++ (false :: r)))) [] [false] [] [] []) k else (mk (pairs A ++ (false :: (pairs B ++ (false :: r)))) [] [false] [] [] []) k) = mk (pairs B ++ (false :: r)) [] (pairs A.reverse ++ [false]) [] [] [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e2] at h2
  have h3 := Run.blk (TMC.B.pushC 3 false (TMC.B.pushC 4 false .done) : BB 6) (none, mk (pairs B ++ (false :: r)) [] (pairs A.reverse ++ [false]) [] [] [])
  have e3 : Blk.run (TMC.B.pushC 3 false (TMC.B.pushC 4 false .done) : BB 6) (none, mk (pairs B ++ (false :: r)) [] (pairs A.reverse ++ [false]) [] [] []) = (none, mk (pairs B ++ (false :: r)) [] (pairs A.reverse ++ [false]) [false] [false] []) := by
    simp only [TMC.B.pushC, Blk.run]; congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e3] at h3
  have h4 := movePairs_run (0 : Fin 6) [3, 4] (by simp) (by simp) B r none (mk (pairs B ++ (false :: r)) [] (pairs A.reverse ++ [false]) [false] [false] []) (by simp [mk])
  have e4 : (fun k => if k = (0 : Fin 6) then r else if k ∈ [(3 : Fin 6), (4 : Fin 6)] then pairs B.reverse ++ (mk (pairs B ++ (false :: r)) [] (pairs A.reverse ++ [false]) [false] [false] []) k else (mk (pairs B ++ (false :: r)) [] (pairs A.reverse ++ [false]) [false] [false] []) k) = mk r [] (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) (pairs B.reverse ++ [false]) [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e4] at h4
  have h5 := moveTo_run (0 : Fin 6) [5] (by simp) (by simp) none (mk r [] (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) (pairs B.reverse ++ [false]) [])
  have e5 : moveToS (0 : Fin 6) [5] (mk r [] (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) (pairs B.reverse ++ [false]) []) = mk [] [] (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) (pairs B.reverse ++ [false]) r.reverse := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e5] at h5
  have h6 := moveTo_run (5 : Fin 6) [1] (by simp) (by simp) none (mk [] [] (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) (pairs B.reverse ++ [false]) r.reverse)
  have e6 : moveToS (5 : Fin 6) [1] (mk [] [] (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) (pairs B.reverse ++ [false]) r.reverse) = mk [] r (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) (pairs B.reverse ++ [false]) [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e6] at h6
  have h7 := Run.blk (TMC.B.pushC 1 false .done : BB 6) (none, mk [] r (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) (pairs B.reverse ++ [false]) [])
  have e7 : Blk.run (TMC.B.pushC 1 false .done : BB 6) (none, mk [] r (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) (pairs B.reverse ++ [false]) []) = (none, mk [] (false :: r) (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) (pairs B.reverse ++ [false]) []) := by
    simp only [TMC.B.pushC, Blk.run]; congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e7] at h7
  have h8 := movePairs_run (4 : Fin 6) [1] (by simp) (by simp) B.reverse [] none (mk [] (false :: r) (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) (pairs B.reverse ++ [false]) []) (by simp [mk])
  have e8 : (fun k => if k = (4 : Fin 6) then [] else if k ∈ [(1 : Fin 6)] then pairs B.reverse.reverse ++ (mk [] (false :: r) (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) (pairs B.reverse ++ [false]) []) k else (mk [] (false :: r) (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) (pairs B.reverse ++ [false]) []) k) = mk [] (pairs B ++ (false :: r)) (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) [] [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e8] at h8
  have h9 := Run.blk (TMC.B.pushC 1 false .done : BB 6) (none, mk [] (pairs B ++ (false :: r)) (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) [] [])
  have e9 : Blk.run (TMC.B.pushC 1 false .done : BB 6) (none, mk [] (pairs B ++ (false :: r)) (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) [] []) = (none, mk [] (false :: (pairs B ++ (false :: r))) (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) [] []) := by
    simp only [TMC.B.pushC, Blk.run]; congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e9] at h9
  have h10 := movePairs_run (2 : Fin 6) [1] (by simp) (by simp) A.reverse [] none (mk [] (false :: (pairs B ++ (false :: r))) (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) [] []) (by simp [mk])
  have e10 : (fun k => if k = (2 : Fin 6) then [] else if k ∈ [(1 : Fin 6)] then pairs A.reverse.reverse ++ (mk [] (false :: (pairs B ++ (false :: r))) (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) [] []) k else (mk [] (false :: (pairs B ++ (false :: r))) (pairs A.reverse ++ [false]) (pairs B.reverse ++ [false]) [] []) k) = mk [] (pairs A ++ (false :: (pairs B ++ (false :: r)))) [] (pairs B.reverse ++ [false]) [] [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e10] at h10
  have h11 := Run.blk (TMC.B.pushC 1 false .done : BB 6) (none, mk [] (pairs A ++ (false :: (pairs B ++ (false :: r)))) [] (pairs B.reverse ++ [false]) [] [])
  have e11 : Blk.run (TMC.B.pushC 1 false .done : BB 6) (none, mk [] (pairs A ++ (false :: (pairs B ++ (false :: r)))) [] (pairs B.reverse ++ [false]) [] []) = (none, mk [] (false :: (pairs A ++ (false :: (pairs B ++ (false :: r))))) [] (pairs B.reverse ++ [false]) [] []) := by
    simp only [TMC.B.pushC, Blk.run]; congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e11] at h11
  have h12 := movePairs_run (3 : Fin 6) [1] (by simp) (by simp) B.reverse [] none (mk [] (false :: (pairs A ++ (false :: (pairs B ++ (false :: r))))) [] (pairs B.reverse ++ [false]) [] []) (by simp [mk])
  have e12 : (fun k => if k = (3 : Fin 6) then [] else if k ∈ [(1 : Fin 6)] then pairs B.reverse.reverse ++ (mk [] (false :: (pairs A ++ (false :: (pairs B ++ (false :: r))))) [] (pairs B.reverse ++ [false]) [] []) k else (mk [] (false :: (pairs A ++ (false :: (pairs B ++ (false :: r))))) [] (pairs B.reverse ++ [false]) [] []) k) = mk [] (pairs B ++ (false :: (pairs A ++ (false :: (pairs B ++ (false :: r)))))) [] [] [] [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e12] at h12
  refine ⟨_, ?_, (Run.seq h1 (Run.seq h2 (Run.seq h3 (Run.seq h4 (Run.seq h5 (Run.seq h6 (Run.seq h7 (Run.seq h8 (Run.seq h9 (Run.seq h10 (Run.seq h11 h12)))))))))))⟩
  simp [mk]
  omega


/-- `(a, b, r) ↦ (b, a, b, r)` -/
theorem overR_polyTime : PEqualNP.Library.ComputableInPolyTime
    (fun p : ℕ × ℕ × List Bool => encodeNat p.1 ++ encodeNat p.2.1 ++ p.2.2)
    (fun q : ℕ × ℕ × ℕ × List Bool => encodeNat q.1 ++ encodeNat q.2.1 ++ encodeNat q.2.2.1 ++ q.2.2.2)
    (fun p => (p.2.1, p.1, p.2.1, p.2.2)) := by
  refine computableInPolyTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ overP 0 1 none
    (Equiv.refl _) (Equiv.refl _) (Polynomial.C 10 * Polynomial.X + Polynomial.C 40) (fun p => ?_)
  obtain ⟨t, ht, hr⟩ := overP_run (Nat.bits p.1) (Nat.bits p.2.1) p.2.2
  simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1, List.append_assoc]
  simp only [enc_split]
  refine ⟨_, ?_, hr⟩
  simp [encodeNat]
  have h1 : (pairs (Nat.bits p.1)).length = 2 * (Nat.bits p.1).length := length_pairs _
  have h2 : (pairs (Nat.bits p.2.1)).length = 2 * (Nat.bits p.2.1).length := length_pairs _
  simp [pairs] at h1 h2
  omega

/-- `overR_polyTime` with its step bound kept explicit. -/
theorem overR_time : PEqualNP.Library.ComputableInTime
    (fun p : ℕ × ℕ × List Bool => encodeNat p.1 ++ encodeNat p.2.1 ++ p.2.2)
    (fun q : ℕ × ℕ × ℕ × List Bool => encodeNat q.1 ++ encodeNat q.2.1 ++ encodeNat q.2.2.1 ++ q.2.2.2)
    (fun p => (p.2.1, p.1, p.2.1, p.2.2)) (fun n => 10 * n + 40) := by
  refine computableInTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ overP 0 1 none
    (Equiv.refl _) (Equiv.refl _) (fun n => 10 * n + 40) (fun p => ?_)
  obtain ⟨t, ht, hr⟩ := overP_run (Nat.bits p.1) (Nat.bits p.2.1) p.2.2
  simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1, List.append_assoc]
  simp only [enc_split]
  refine ⟨_, ?_, hr⟩
  simp [encodeNat]
  have h1 : (pairs (Nat.bits p.1)).length = 2 * (Nat.bits p.1).length := length_pairs _
  have h2 : (pairs (Nat.bits p.2.1)).length = 2 * (Nat.bits p.2.1).length := length_pairs _
  simp [pairs] at h1 h2
  omega

end TMC.Stack

#print axioms TMC.Stack.dupR_polyTime
#print axioms TMC.Stack.swapR_polyTime
#print axioms TMC.Stack.dropR_polyTime
#print axioms TMC.Stack.pushR_polyTime
#print axioms TMC.Stack.rotR_polyTime
#print axioms TMC.Stack.overR_polyTime
