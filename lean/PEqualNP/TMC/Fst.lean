import PEqualNP.TMC.Lookup

/-! # First component on the Bool form: `pairs x ++ false :: y ↦ pairs x ++ [false]` -/

namespace TMC.Fst
open TMC Prog TMC.Add TMC.ZipNat TMC.Conv TMC.Pad PEqualNP.CircuitLowerBounds

def fstP : BP 6 :=
  .seq (.blk (TMC.B.pushC 2 false .done)) (.seq (movePairs 0 [2]) (.seq (moveTo 0 [])
    (.seq (.blk (TMC.B.pushC 1 false .done)) (movePairs 2 [1]))))

theorem fstP_run (x y : List Bool) :
    Run fstP (none, mk (pairs x ++ false :: y) [] [] [] [] [])
      (none, mk [] (pairs x ++ [false]) [] [] [] []) (4 * x.length + 2 * y.length + 10) := by
  have h1 := Run.blk (TMC.B.pushC 2 false .done : BB 6) (none, mk (pairs x ++ false :: y) [] [] [] [] [])
  have e1 : Blk.run (TMC.B.pushC 2 false .done : BB 6) (none, mk (pairs x ++ false :: y) [] [] [] [] []) =
      (none, mk (pairs x ++ false :: y) [] [false] [] [] []) := by
    simp only [TMC.B.pushC, Blk.run]; congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e1] at h1
  have h2 := movePairs_run (0 : Fin 6) [2] (by simp) (by simp) x y none
    (mk (pairs x ++ false :: y) [] [false] [] [] []) (by simp [mk])
  have e2 : (fun k => if k = (0 : Fin 6) then y else if k ∈ [(2 : Fin 6)] then
      pairs x.reverse ++ mk (pairs x ++ false :: y) [] [false] [] [] [] k
      else mk (pairs x ++ false :: y) [] [false] [] [] [] k) = mk y [] (pairs x.reverse ++ [false]) [] [] [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e2] at h2
  have h3 := moveTo_run (0 : Fin 6) [] (by simp) (by simp) none (mk y [] (pairs x.reverse ++ [false]) [] [] [])
  have e3 : moveToS (0 : Fin 6) [] (mk y [] (pairs x.reverse ++ [false]) [] [] []) =
      mk [] [] (pairs x.reverse ++ [false]) [] [] [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e3] at h3
  have h4 := Run.blk (TMC.B.pushC 1 false .done : BB 6) (none, mk [] [] (pairs x.reverse ++ [false]) [] [] [])
  have e4 : Blk.run (TMC.B.pushC 1 false .done : BB 6) (none, mk [] [] (pairs x.reverse ++ [false]) [] [] []) =
      (none, mk [] [false] (pairs x.reverse ++ [false]) [] [] []) := by
    simp only [TMC.B.pushC, Blk.run]; congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e4] at h4
  have h5 := movePairs_run (2 : Fin 6) [1] (by simp) (by simp) x.reverse [] none
    (mk [] [false] (pairs x.reverse ++ [false]) [] [] []) (by simp [mk])
  have e5 : (fun k => if k = (2 : Fin 6) then [] else if k ∈ [(1 : Fin 6)] then
      pairs x.reverse.reverse ++ mk [] [false] (pairs x.reverse ++ [false]) [] [] [] k
      else mk [] [false] (pairs x.reverse ++ [false]) [] [] [] k) = mk [] (pairs x ++ [false]) [] [] [] [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e5] at h5
  have h := Run.seq h1 (Run.seq h2 (Run.seq h3 (Run.seq h4 h5)))
  have et : 1 + (2 * x.length + 3 + (2 * (mk y [] (pairs x.reverse ++ [false]) [] [] [] 0).length + 2 +
      (1 + (2 * x.reverse.length + 3)))) = 4 * x.length + 2 * y.length + 10 := by simp [mk]; ring
  rw [et] at h
  exact h

theorem fstB : PEqualNP.Library.ComputableInPolyTime
    (fun p : List Bool × List Bool => pairs p.1 ++ false :: p.2) (fun r : List Bool => r)
    (fun p => pairs p.1 ++ [false]) := by
  refine computableInPolyTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ fstP 0 1 none
    (Equiv.refl _) (Equiv.refl _) (Polynomial.C 2 * Polynomial.X + Polynomial.C 10) (fun p => ?_)
  simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1]
  refine ⟨_, ?_, fstP_run p.1 p.2⟩
  have : (pairs p.1).length = 2 * p.1.length := length_pairs _
  simp; omega

end TMC.Fst

#print axioms TMC.Fst.fstB
