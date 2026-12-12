import PEqualNP.TMC.Atoms

/-! # Splitting the second component: `(x, y) ↦ (x, y.drop a)`

`chk` in the tableau rows receives `(x, reads ++ i)` with a fixed number `a` of read bits;
`dropB a` recovers `(x, i)` on the Bool form, and `takeB a` the reads.
-/

namespace TMC.Split
open TMC Prog TMC.Add TMC.ZipNat TMC.Conv TMC.Pad TMC.Bridge TMC.Atoms PEqualNP.CircuitLowerBounds
open PEqualNP.Library

/-- Pop `a` symbols from stack 0, then clear the accumulator. -/
def pops : ℕ → BB 6
  | 0 => TMC.B.clr .done
  | a + 1 => TMC.B.popA 0 (pops a)

theorem pops_run : ∀ (a : ℕ) (v : Option Bool) (S : BS 6),
    Blk.run (pops a) (v, S) = (none, Function.update S 0 ((S 0).drop a))
  | 0, v, S => by simp [pops, TMC.B.clr, Blk.run]
  | a + 1, v, S => by
      simp only [pops, TMC.B.popA, Blk.run]
      rw [pops_run a]
      congr 1
      funext k; simp only [Function.update_apply]; split_ifs <;> simp_all [List.drop_tail, Nat.add_comm]

def dropP (a : ℕ) : BP 6 :=
  .seq (.blk (TMC.B.pushC 2 false .done)) (.seq (movePairs 0 [2]) (.seq (.blk (pops a))
  (.seq (moveTo 0 [3]) (.seq (moveTo 3 [1]) (.seq (.blk (TMC.B.pushC 1 false .done)) (movePairs 2 [1]))))))

theorem dropP_run (a : ℕ) (X Y : List Bool) : ∃ t, t ≤ 4 * X.length + 4 * Y.length + 16 ∧
    Run (dropP a) (none, mk (pairs X ++ false :: Y) [] [] [] [] [])
      (none, mk [] (pairs X ++ false :: Y.drop a) [] [] [] []) t := by
  have h1 := Run.blk (TMC.B.pushC 2 false .done : BB 6) (none, mk (pairs X ++ false :: Y) [] [] [] [] [])
  have e1 : Blk.run (TMC.B.pushC 2 false .done : BB 6) (none, mk (pairs X ++ false :: Y) [] [] [] [] []) =
      (none, mk (pairs X ++ false :: Y) [] [false] [] [] []) := by
    simp only [TMC.B.pushC, Blk.run]; congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e1] at h1
  have h2 := movePairs_run (0 : Fin 6) [2] (by simp) (by simp) X Y none
    (mk (pairs X ++ false :: Y) [] [false] [] [] []) (by simp [mk])
  have e2 : (fun k => if k = (0 : Fin 6) then Y else if k ∈ [(2 : Fin 6)] then
      pairs X.reverse ++ mk (pairs X ++ false :: Y) [] [false] [] [] [] k
      else mk (pairs X ++ false :: Y) [] [false] [] [] [] k) = mk Y [] (pairs X.reverse ++ [false]) [] [] [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e2] at h2
  have h3 := Run.blk (pops a) (none, mk Y [] (pairs X.reverse ++ [false]) [] [] [])
  have e3 : Blk.run (pops a) (none, mk Y [] (pairs X.reverse ++ [false]) [] [] []) =
      (none, mk (Y.drop a) [] (pairs X.reverse ++ [false]) [] [] []) := by
    rw [pops_run]
    congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e3] at h3
  have h4 := moveTo_run (0 : Fin 6) [3] (by simp) (by simp) none (mk (Y.drop a) [] (pairs X.reverse ++ [false]) [] [] [])
  have e4 : moveToS (0 : Fin 6) [3] (mk (Y.drop a) [] (pairs X.reverse ++ [false]) [] [] []) =
      mk [] [] (pairs X.reverse ++ [false]) (Y.drop a).reverse [] [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e4] at h4
  have h5 := moveTo_run (3 : Fin 6) [1] (by simp) (by simp) none (mk [] [] (pairs X.reverse ++ [false]) (Y.drop a).reverse [] [])
  have e5 : moveToS (3 : Fin 6) [1] (mk [] [] (pairs X.reverse ++ [false]) (Y.drop a).reverse [] []) =
      mk [] (Y.drop a) (pairs X.reverse ++ [false]) [] [] [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e5] at h5
  have h6 := Run.blk (TMC.B.pushC 1 false .done : BB 6) (none, mk [] (Y.drop a) (pairs X.reverse ++ [false]) [] [] [])
  have e6 : Blk.run (TMC.B.pushC 1 false .done : BB 6) (none, mk [] (Y.drop a) (pairs X.reverse ++ [false]) [] [] []) =
      (none, mk [] (false :: Y.drop a) (pairs X.reverse ++ [false]) [] [] []) := by
    simp only [TMC.B.pushC, Blk.run]; congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e6] at h6
  have h7 := movePairs_run (2 : Fin 6) [1] (by simp) (by simp) X.reverse [] none
    (mk [] (false :: Y.drop a) (pairs X.reverse ++ [false]) [] [] []) (by simp [mk])
  have e7 : (fun k => if k = (2 : Fin 6) then [] else if k ∈ [(1 : Fin 6)] then
      pairs X.reverse.reverse ++ mk [] (false :: Y.drop a) (pairs X.reverse ++ [false]) [] [] [] k
      else mk [] (false :: Y.drop a) (pairs X.reverse ++ [false]) [] [] [] k) =
      mk [] (pairs X ++ false :: Y.drop a) [] [] [] [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e7] at h7
  refine ⟨_, ?_, Run.seq h1 (Run.seq h2 (Run.seq h3 (Run.seq h4 (Run.seq h5 (Run.seq h6 h7)))))⟩
  simp [mk]; omega

/-- **Drop `a` bits of the second component**, on the Bool form. -/
theorem dropB (a : ℕ) : ComputableInPolyTime EB EB (fun p : List Bool × List Bool => (p.1, p.2.drop a)) := by
  refine computableInPolyTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ (dropP a) 0 1 none
    (Equiv.refl _) (Equiv.refl _) (Polynomial.C 4 * Polynomial.X + Polynomial.C 17) (fun p => ?_)
  obtain ⟨t, ht, hr⟩ := dropP_run a p.1 p.2
  simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1]
  refine ⟨t, ?_, hr⟩
  have : (pairs p.1).length = 2 * p.1.length := length_pairs _
  simp; omega

/-- **The first `a` bits of the second component** (padded with `false` if shorter). -/
theorem takeB (a : ℕ) : ComputableInPolyTime EB (fun y : List Bool => y)
    (fun p : List Bool × List Bool => padTo (List.replicate a false) p.2) := by
  have h := TMC.Pipeline.comp sndB (TMC.Table.table_polyTime a id)
  exact h

end TMC.Split

#print axioms TMC.Split.dropB
#print axioms TMC.Split.takeB
