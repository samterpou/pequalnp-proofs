import PEqualNP.TMC.Table
import PEqualNP.TMC.Fan

/-! # From `(x, i)` to the head-function input format

`eu_polyTime j : (x, i) ↦ (j, |x|, ν i)` in format `EU` (unary, unary, `Nat.bits`), on `encodePair`.
`headOf hP j`: composing with a head-position machine `P` gives `(x, i) ↦ Nat.bits (P (j, |x|, ν i))`.
-/

namespace TMC.Index
open TMC Prog TMC.Add TMC.ZipNat TMC.Conv TMC.Pad TMC.Bridge PEqualNP.CircuitLowerBounds

theorem nu_eq_val : ∀ l : List Bool, nu l = TMC.Cmp.val l
  | [] => rfl
  | x :: t => by
      have := nu_eq_val t
      simp only [nu, List.foldr_cons] at this ⊢
      rw [this, TMC.Cmp.val]; cases x <;> simp <;> ring

theorem bits_nu (l : List Bool) : Nat.bits (nu l) = ZipN.norm l := by
  rw [nu_eq_val, ZipN.bits_val_norm]

variable {n : ℕ}

/-! ### pairs → unary length -/

def lenB (a b : Fin n) : BB n := TMC.B.popA a (TMC.B.popA a (TMC.B.pushC b true (TMC.B.peekA a .done)))

theorem lenL_run (a b : Fin n) (hab : a ≠ b) (R : List Bool) : ∀ (D : List Bool) (S : BS n),
    S a = pairs D ++ false :: R →
    ∃ t, t ≤ 2 * D.length + 1 ∧
      Run (.whil (accSat id) (.blk (lenB a b)) : BP n) ((S a).head?, S)
        (some false, Function.update (Function.update S a (false :: R)) b (List.replicate D.length true ++ S b)) t
  | [], S, h => ⟨1, le_refl _, by
      have h' : S a = false :: R := by simpa [pairs] using h
      refine Run.reto (Run.whil_f (by simp [h', accSat])) ?_
      rw [h']
      simp only [List.head?_cons, List.length_nil, List.replicate_zero, List.nil_append]
      rw [upd_self_of S a _ h', Function.update_eq_self]⟩
  | x :: D, S, h => by
      have h' : S a = true :: x :: (pairs D ++ false :: R) := by simpa [pairs] using h
      let S' := Function.update (Function.update S a (pairs D ++ false :: R)) b (true :: S b)
      obtain ⟨t', ht', hr⟩ := lenL_run a b hab R D S' (by simp [S', Function.update_apply, hab])
      refine ⟨1 + t' + 1, by simp; omega, ?_⟩
      have hb : Blk.run (lenB a b) ((S a).head?, S) = ((S' a).head?, S') := by
        simp only [lenB, TMC.B.popA, TMC.B.pushC, TMC.B.peekA, Blk.run, h']
        congr 1
        · simp [S', Function.update_apply, hab]
        · funext k; simp only [S', Function.update_apply]; split_ifs <;> simp_all
      have e : Function.update (Function.update S' a (false :: R)) b (List.replicate D.length true ++ S' b) =
          Function.update (Function.update S a (false :: R)) b (List.replicate (x :: D).length true ++ S b) := by
        funext k; simp only [S', Function.update_apply]; split_ifs <;> simp_all [List.replicate_succ']
      rw [← e]
      exact Run.whil_t (by simp [h', accSat]) (hb ▸ Run.blk _ _) hr

/-! ### the machine -/

def euP (j : ℕ) : BP 6 :=
  .seq (.blk (TMC.B.peekA 0 .done)) (.seq (.whil (accSat id) (.blk (lenB 0 2)))
  (.seq (.blk (TMC.B.popA 0 .done)) (.seq (moveTo 0 [3]) (.seq (moveWhile 3 (fun b => !b) [])
  (.seq (moveTo 3 [1]) (.seq (.blk (TMC.B.pushC 1 false .done)) (.seq (moveTo 2 [1])
  (.blk (TMC.B.pushC 1 false (pushL 1 (List.replicate j true) .done))))))))))

theorem euP_run (j : ℕ) (X I : List Bool) : ∃ t, t ≤ 4 * X.length + 6 * I.length + 16 ∧
    Run (euP j) (none, mk (pairs X ++ false :: I) [] [] [] [] [])
      (none, mk [] (List.replicate j true ++ false :: (List.replicate X.length true ++ false :: ZipN.norm I))
        [] [] [] []) t := by
  have h1 := Run.blk (TMC.B.peekA 0 .done : BB 6) (none, mk (pairs X ++ false :: I) [] [] [] [] [])
  have e1 : Blk.run (TMC.B.peekA 0 .done : BB 6) (none, mk (pairs X ++ false :: I) [] [] [] [] []) =
      ((mk (pairs X ++ false :: I) [] [] [] [] [] 0).head?, mk (pairs X ++ false :: I) [] [] [] [] []) := by
    simp [TMC.B.peekA, Blk.run]
  rw [e1] at h1
  obtain ⟨t2, ht2, h2⟩ := lenL_run (0 : Fin 6) 2 (by decide) I X (mk (pairs X ++ false :: I) [] [] [] [] []) (by simp [mk])
  have e2 : Function.update (Function.update (mk (pairs X ++ false :: I) [] [] [] [] []) 0 (false :: I)) 2
      (List.replicate X.length true ++ mk (pairs X ++ false :: I) [] [] [] [] [] 2) =
      mk (false :: I) [] (List.replicate X.length true) [] [] [] := by
    funext k; fin_cases k <;> simp [mk, Function.update_apply]
  rw [e2] at h2
  have h3 := Run.blk (TMC.B.popA 0 .done : BB 6) (some false, mk (false :: I) [] (List.replicate X.length true) [] [] [])
  have e3 : Blk.run (TMC.B.popA 0 .done : BB 6) (some false, mk (false :: I) [] (List.replicate X.length true) [] [] []) =
      (some false, mk I [] (List.replicate X.length true) [] [] []) := by
    simp only [TMC.B.popA, Blk.run]
    refine Prod.ext (by simp [mk]) ?_
    funext k; fin_cases k <;> simp [mk, Function.update_apply]
  rw [e3] at h3
  have h4 := moveTo_run (0 : Fin 6) [3] (by simp) (by simp) (some false) (mk I [] (List.replicate X.length true) [] [] [])
  have e4 : moveToS (0 : Fin 6) [3] (mk I [] (List.replicate X.length true) [] [] []) =
      mk [] [] (List.replicate X.length true) I.reverse [] [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e4] at h4
  have h5 := moveWhile_run (3 : Fin 6) (fun b => !b) [] (by simp) (by simp) none
    (mk [] [] (List.replicate X.length true) I.reverse [] [])
  have e5 : moveWhileS (3 : Fin 6) (fun b => !b) [] (mk [] [] (List.replicate X.length true) I.reverse [] []) =
      mk [] [] (List.replicate X.length true) (I.reverse.dropWhile (fun b => !b)) [] [] := by
    funext k; fin_cases k <;> simp [moveWhileS, mk]
  rw [e5] at h5
  have h6 := moveTo_run (3 : Fin 6) [1] (by simp) (by simp)
    (((mk [] [] (List.replicate X.length true) I.reverse [] [] 3).dropWhile (fun b => !b)).head?)
    (mk [] [] (List.replicate X.length true) (I.reverse.dropWhile (fun b => !b)) [] [])
  have e6 : moveToS (3 : Fin 6) [1] (mk [] [] (List.replicate X.length true) (I.reverse.dropWhile (fun b => !b)) [] []) =
      mk [] (ZipN.norm I) (List.replicate X.length true) [] [] [] := by
    funext k; fin_cases k <;> simp [moveToS, mk, ZipN.norm]
  rw [e6] at h6
  have h7 := Run.blk (TMC.B.pushC 1 false .done : BB 6) (none, mk [] (ZipN.norm I) (List.replicate X.length true) [] [] [])
  have e7 : Blk.run (TMC.B.pushC 1 false .done : BB 6) (none, mk [] (ZipN.norm I) (List.replicate X.length true) [] [] []) =
      (none, mk [] (false :: ZipN.norm I) (List.replicate X.length true) [] [] []) := by
    simp only [TMC.B.pushC, Blk.run]; congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e7] at h7
  have h8 := moveTo_run (2 : Fin 6) [1] (by simp) (by simp) none (mk [] (false :: ZipN.norm I) (List.replicate X.length true) [] [] [])
  have e8 : moveToS (2 : Fin 6) [1] (mk [] (false :: ZipN.norm I) (List.replicate X.length true) [] [] []) =
      mk [] (List.replicate X.length true ++ false :: ZipN.norm I) [] [] [] [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e8] at h8
  have h9 := Run.blk (TMC.B.pushC 1 false (pushL 1 (List.replicate j true) .done) : BB 6)
    (none, mk [] (List.replicate X.length true ++ false :: ZipN.norm I) [] [] [] [])
  have e9 : Blk.run (TMC.B.pushC 1 false (pushL 1 (List.replicate j true) .done) : BB 6)
      (none, mk [] (List.replicate X.length true ++ false :: ZipN.norm I) [] [] [] []) =
      (none, mk [] (List.replicate j true ++ false :: (List.replicate X.length true ++ false :: ZipN.norm I)) [] [] [] []) := by
    simp only [TMC.B.pushC, Blk.run, run_pushL]
    congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e9] at h9
  refine ⟨_, ?_, Run.seq h1 (Run.seq h2 (Run.seq h3 (Run.seq h4 (Run.seq h5 (Run.seq h6 (Run.seq h7 (Run.seq h8 h9)))))))⟩
  have l1 : (I.reverse.takeWhile (fun b => !b)).length ≤ I.length := by
    simpa using (List.takeWhile_prefix (fun b => !b) (l := I.reverse)).length_le
  have l2 : (I.reverse.dropWhile (fun b => !b)).length ≤ I.length := by
    simpa using (List.dropWhile_suffix (fun b => !b) (l := I.reverse)).length_le
  simp [mk] at ht2 l1 l2 ⊢
  omega

theorem euB_polyTime (j : ℕ) : PEqualNP.Library.ComputableInPolyTime
    (fun p : List Bool × List Bool => pairs p.1 ++ false :: p.2) EU (fun p => (j, p.1.length, nu p.2)) := by
  refine computableInPolyTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ (euP j) 0 1 none
    (Equiv.refl _) (Equiv.refl _) (Polynomial.C 6 * Polynomial.X + Polynomial.C 17) (fun p => ?_)
  obtain ⟨t, ht, hr⟩ := euP_run j p.1 p.2
  simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1]
  refine ⟨t, ?_, by simpa [EU, bits_nu] using hr⟩
  have : (pairs p.1).length = 2 * p.1.length := length_pairs _
  simp; omega

/-- **Head input from an index**: `(x, i) ↦ (j, |x|, ν i)` on `encodePair`, in the format `EU`. -/
theorem eu_polyTime (j : ℕ) : PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair EU
    (fun p : List Bool × List Bool => (j, p.1.length, nu p.2)) := by
  have h := TMC.Pipeline.comp
    (TMC.Pipeline.retype PEqualNP.Library.encodePair (fun p : List Bool × List Bool => pairs p.1 ++ false :: p.2)
      (fun p => p) id (fun _ => rfl) (fun _ => rfl) pairIn_polyTime) (euB_polyTime j)
  exact h

/-- **Head positions of an index**: with a machine for `P`, `(x, i) ↦ Nat.bits (P (j, |x|, ν i))`. -/
theorem headOf {P : ℕ × ℕ × ℕ → ℕ} (hP : PEqualNP.Library.ComputableInPolyTime EU Nat.bits P) (j : ℕ) :
    PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair Nat.bits
      (fun p : List Bool × List Bool => P (j, p.1.length, nu p.2)) :=
  TMC.Pipeline.comp (eu_polyTime j) hP

end TMC.Index

#print axioms TMC.Index.headOf
