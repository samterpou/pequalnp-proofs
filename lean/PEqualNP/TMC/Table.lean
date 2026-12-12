import PEqualNP.TMC.Pad

/-! # Finite tables: any function of a fixed-length prefix is polynomial-time

`tree K f` is a decision-tree block of depth `K`: it pops `K` bits (missing bits read as `false`)
and pushes `f` of them. Hence for any `f : List Bool → List Bool` and `K`,
`x ↦ f (padTo (replicate K false) x)` is polynomial-time (`table_polyTime`), and likewise any
`f : List Bool → Bool` with `encodeBool` output (`tableB_polyTime`).
Uses: finite transition tables, decoding fixed-width fields, Boolean logic on fixed-width inputs.
-/

namespace TMC.Table
open TMC Prog TMC.Add TMC.ZipNat TMC.Conv TMC.Pad PEqualNP.CircuitLowerBounds

def tree : ℕ → (List Bool → List Bool) → BB 6
  | 0, f => TMC.B.clr (pushL 1 (f []).reverse .done)
  | K + 1, f => TMC.B.popA 0 (.branch (accSat id) (tree K (fun l => f (true :: l))) (tree K (fun l => f (false :: l))))

theorem tree_run : ∀ (K : ℕ) (f : List Bool → List Bool) (v : Option Bool) (S : BS 6),
    Blk.run (tree K f) (v, S) =
      (none, Function.update (Function.update S 0 ((S 0).drop K)) 1
        (f (padTo (List.replicate K false) (S 0)) ++ S 1))
  | 0, f, v, S => by
      simp only [tree, TMC.B.clr, Blk.run, run_pushL, List.reverse_reverse, List.drop_zero]
      congr 1
      simp [padTo]
  | K + 1, f, v, S => by
      simp only [tree, TMC.B.popA, Blk.run]
      rw [List.replicate_succ, padTo_cons]
      cases h : S 0 with
      | nil =>
        simp only [List.head?_nil, accSat, cond_false, Option.getD_none, List.tail_nil]
        rw [tree_run K]
        congr 1
        funext k; simp only [Function.update_apply]; split_ifs <;> simp_all [padTo]
      | cons b t =>
        simp only [List.head?_cons, Option.getD_some, List.tail_cons]
        cases b
        · simp only [accSat, id, cond_false]
          rw [tree_run K]
          congr 1
          funext k; simp only [Function.update_apply]; split_ifs <;> simp_all
        · simp only [accSat, id, cond_true]
          rw [tree_run K]
          congr 1
          funext k; simp only [Function.update_apply]; split_ifs <;> simp_all

def tableP (K : ℕ) (f : List Bool → List Bool) : BP 6 := .seq (.blk (tree K f)) (moveTo 0 [])

/-- **Finite table**: `x ↦ f (first K bits of x, padded with false)` is polynomial-time. -/
theorem table_polyTime (K : ℕ) (f : List Bool → List Bool) :
    PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x) (fun y : List Bool => y)
      (fun x => f (padTo (List.replicate K false) x)) := by
  refine computableInPolyTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ (tableP K f) 0 1 none
    (Equiv.refl _) (Equiv.refl _) (Polynomial.C 2 * Polynomial.X + Polynomial.C 4) (fun x => ?_)
  simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1]
  have h1 := Run.blk (tree K f) (none, mk x [] [] [] [] [])
  rw [tree_run] at h1
  have h2 := moveTo_run (0 : Fin 6) [] (by simp) (by simp) none
    (Function.update (Function.update (mk x [] [] [] [] []) 0 ((mk x [] [] [] [] [] 0).drop K)) 1
      (f (padTo (List.replicate K false) (mk x [] [] [] [] [] 0)) ++ mk x [] [] [] [] [] 1))
  have e2 : moveToS (0 : Fin 6) []
      (Function.update (Function.update (mk x [] [] [] [] []) 0 ((mk x [] [] [] [] [] 0).drop K)) 1
        (f (padTo (List.replicate K false) (mk x [] [] [] [] [] 0)) ++ mk x [] [] [] [] [] 1)) =
      mk [] (f (padTo (List.replicate K false) x)) [] [] [] [] := by
    funext k; fin_cases k <;> simp [moveToS, mk, Function.update_apply]
  rw [e2] at h2
  refine ⟨_, ?_, Run.seq h1 h2⟩
  simp [Function.update_apply, mk]
  omega

/-- **Finite Boolean table** with `encodeBool` output. -/
theorem tableB_polyTime (K : ℕ) (f : List Bool → Bool) :
    PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x) Computability.encodeBool
      (fun x => f (padTo (List.replicate K false) x)) :=
  TMC.Pipeline.retype _ _ _ id (fun _ => rfl) (fun _ => rfl) (table_polyTime K (fun l => [f l]))

end TMC.Table

#print axioms TMC.Table.table_polyTime
#print axioms TMC.Table.tableB_polyTime
