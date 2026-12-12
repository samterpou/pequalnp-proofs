import PEqualNP.TMC.Bridge

/-! # Fixed-length output: `padTo I A = (A ++ falses).take I.length`

`idx`-style machines must return a bit string of an exact length whose little-endian value is
an index. `padTo I A` has length `I.length`, and keeps the value of `A` when `A.length ≤ I.length`.
-/

namespace TMC.Pad
open TMC Prog TMC.Add TMC.ZipNat TMC.Conv TMC.Bridge PEqualNP.CircuitLowerBounds

def padTo (I A : List Bool) : List Bool := (A ++ List.replicate I.length false).take I.length

theorem length_padTo (I A : List Bool) : (padTo I A).length = I.length := by
  simp [padTo]

theorem padTo_of_le (I A : List Bool) (h : A.length ≤ I.length) :
    padTo I A = A ++ List.replicate (I.length - A.length) false := by
  simp only [padTo, List.take_append, List.take_of_length_le h, List.take_replicate]
  congr 2; omega

theorem take_rep_succ (A : List Bool) (n : ℕ) :
    (A ++ List.replicate (n + 1) false).take n = (A ++ List.replicate n false).take n := by
  simp only [List.take_append, List.take_replicate]
  congr 2; omega

theorem padTo_cons (x : Bool) (I A : List Bool) :
    padTo (x :: I) A = A.head?.getD false :: padTo I A.tail := by
  cases A with
  | nil => simp [padTo, List.replicate_succ]
  | cons y A =>
    simp only [padTo, List.length_cons, List.cons_append, List.take_succ_cons, List.head?_cons,
      Option.getD_some, List.tail_cons]
    rw [take_rep_succ]

variable {n : ℕ}

def padB (a c d : Fin n) : BB n :=
  TMC.B.popA a (TMC.B.popA c (TMC.B.pushA d (TMC.B.peekA a .done)))

theorem padL_run (a c d : Fin n) (hac : a ≠ c) (had : a ≠ d) (hcd : c ≠ d) :
    ∀ (I A : List Bool) (S : BS n), S a = I → S c = A →
    ∃ t, t ≤ 2 * I.length + 1 ∧
      Run (.whil full (.blk (padB a c d)) : BP n) ((S a).head?, S)
        (none, Function.update (Function.update (Function.update S a []) c (A.drop I.length)) d
          ((padTo I A).reverse ++ S d)) t
  | [], A, S, h, hA => ⟨1, le_refl _, by
      refine Run.reto (Run.whil_f (by simp [h, full])) ?_
      rw [h]
      simp only [List.head?_nil, List.length_nil, List.drop_zero, padTo, List.take_zero,
        List.reverse_nil, List.nil_append]
      rw [upd_self_of S a [] h, upd_self_of S c A hA, Function.update_eq_self]⟩
  | x :: I, A, S, h, hA => by
      let S' := Function.update (Function.update (Function.update S a I) c A.tail) d
        (A.head?.getD false :: S d)
      obtain ⟨t', ht', hr⟩ := padL_run a c d hac had hcd I A.tail S'
        (by simp [S', Function.update_apply, hac, had]) (by simp [S', Function.update_apply, hcd])
      refine ⟨1 + t' + 1, by simp; omega, ?_⟩
      have hb : Blk.run (padB a c d) ((S a).head?, S) = ((S' a).head?, S') := by
        simp only [padB, TMC.B.popA, TMC.B.pushA, TMC.B.peekA, Blk.run, h]
        congr 1
        · simp [S', Function.update_apply, hac, had]
        · funext k; simp only [S', Function.update_apply]
          split_ifs <;> simp_all
      have e : Function.update (Function.update (Function.update S' a []) c (A.tail.drop I.length)) d
            ((padTo I A.tail).reverse ++ S' d) =
          Function.update (Function.update (Function.update S a []) c (A.drop (x :: I).length)) d
            ((padTo (x :: I) A).reverse ++ S d) := by
        rw [padTo_cons]
        funext k; simp only [S', Function.update_apply]
        split_ifs <;> simp_all [List.drop_tail, Nat.add_comm]
      rw [← e]
      exact Run.whil_t (by simp [h, full]) (hb ▸ Run.blk _ _) hr

def padP : BP 6 :=
  .seq (.blk (TMC.B.peekA 0 .done)) (.seq (.whil (accSat id) (.blk (outB 0 2)))
  (.seq (.blk (TMC.B.popA 0 .done)) (.seq (moveTo 2 [3])
  (.seq (.blk (TMC.B.peekA 0 .done)) (.seq (.whil full (.blk (padB 0 3 4)))
  (.seq (moveTo 3 []) (moveTo 4 [1])))))))

theorem padP_run (A I : List Bool) : ∃ t, t ≤ 8 * A.length + 4 * I.length + 14 ∧
    Run padP (none, mk (pairs A ++ false :: I) [] [] [] [] []) (none, mk [] (padTo I A) [] [] [] []) t := by
  have h1 := Run.blk (TMC.B.peekA 0 .done : BB 6) (none, mk (pairs A ++ false :: I) [] [] [] [] [])
  have e1 : Blk.run (TMC.B.peekA 0 .done : BB 6) (none, mk (pairs A ++ false :: I) [] [] [] [] []) =
      ((mk (pairs A ++ false :: I) [] [] [] [] [] 0).head?, mk (pairs A ++ false :: I) [] [] [] [] []) := by
    simp [TMC.B.peekA, Blk.run]
  rw [e1] at h1
  obtain ⟨t2, ht2, h2⟩ := outL_run (0 : Fin 6) 2 (by decide) I A (mk (pairs A ++ false :: I) [] [] [] [] []) (by simp [mk])
  have e2 : Function.update (Function.update (mk (pairs A ++ false :: I) [] [] [] [] []) 0 (false :: I)) 2
      (A.reverse ++ mk (pairs A ++ false :: I) [] [] [] [] [] 2) = mk (false :: I) [] A.reverse [] [] [] := by
    funext k; fin_cases k <;> simp [mk, Function.update_apply]
  rw [e2] at h2
  have h3 := Run.blk (TMC.B.popA 0 .done : BB 6) (some false, mk (false :: I) [] A.reverse [] [] [])
  have e3 : Blk.run (TMC.B.popA 0 .done : BB 6) (some false, mk (false :: I) [] A.reverse [] [] []) =
      (some false, mk I [] A.reverse [] [] []) := by
    simp only [TMC.B.popA, Blk.run]
    refine Prod.ext (by simp [mk]) ?_
    funext k; fin_cases k <;> simp [mk, Function.update_apply]
  rw [e3] at h3
  have h4 := moveTo_run (2 : Fin 6) [3] (by simp) (by simp) (some false) (mk I [] A.reverse [] [] [])
  have e4 : moveToS (2 : Fin 6) [3] (mk I [] A.reverse [] [] []) = mk I [] [] A [] [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e4] at h4
  have h5 := Run.blk (TMC.B.peekA 0 .done : BB 6) (none, mk I [] [] A [] [])
  have e5 : Blk.run (TMC.B.peekA 0 .done : BB 6) (none, mk I [] [] A [] []) =
      ((mk I [] [] A [] [] 0).head?, mk I [] [] A [] []) := by
    simp [TMC.B.peekA, Blk.run]
  rw [e5] at h5
  obtain ⟨t6, ht6, h6⟩ := padL_run (0 : Fin 6) 3 4 (by decide) (by decide) (by decide) I A
    (mk I [] [] A [] []) (by simp [mk]) (by simp [mk])
  have e6 : Function.update (Function.update (Function.update (mk I [] [] A [] []) 0 []) 3 (A.drop I.length)) 4
      ((padTo I A).reverse ++ mk I [] [] A [] [] 4) = mk [] [] [] (A.drop I.length) (padTo I A).reverse [] := by
    funext k; fin_cases k <;> simp [mk, Function.update_apply]
  rw [e6] at h6
  have h7 := moveTo_run (3 : Fin 6) [] (by simp) (by simp) none (mk [] [] [] (A.drop I.length) (padTo I A).reverse [])
  have e7 : moveToS (3 : Fin 6) [] (mk [] [] [] (A.drop I.length) (padTo I A).reverse []) =
      mk [] [] [] [] (padTo I A).reverse [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e7] at h7
  have h8 := moveTo_run (4 : Fin 6) [1] (by simp) (by simp) none (mk [] [] [] [] (padTo I A).reverse [])
  have e8 : moveToS (4 : Fin 6) [1] (mk [] [] [] [] (padTo I A).reverse []) = mk [] (padTo I A) [] [] [] [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e8] at h8
  refine ⟨_, ?_, Run.seq h1 (Run.seq h2 (Run.seq h3 (Run.seq h4 (Run.seq h5 (Run.seq h6 (Run.seq h7 h8))))))⟩
  have l1 := length_padTo I A
  simp [mk, l1] at ht6 ⊢
  omega

/-- Padding, on the self-delimiting Bool form `pairs A ++ false :: I`. -/
theorem padB_polyTime : PEqualNP.Library.ComputableInPolyTime
    (fun p : List Bool × List Bool => pairs p.1 ++ false :: p.2) (fun x : List Bool => x)
    (fun p => padTo p.2 p.1) := by
  refine computableInPolyTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ padP 0 1 none
    (Equiv.refl _) (Equiv.refl _) (Polynomial.C 8 * Polynomial.X + Polynomial.C 15) (fun p => ?_)
  obtain ⟨t, ht, hr⟩ := padP_run p.1 p.2
  simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1]
  refine ⟨t, ?_, hr⟩
  have : (pairs p.1).length = 2 * p.1.length := length_pairs _
  simp; omega

/-- **Padding on `encodePair`**: `(A, I) ↦ padTo I A`, length `I.length`. -/
theorem pad_polyTime : PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
    (fun x : List Bool => x) (fun p : List Bool × List Bool => padTo p.2 p.1) :=
  TMC.Pipeline.comp
    (TMC.Pipeline.retype PEqualNP.Library.encodePair (fun p : List Bool × List Bool => pairs p.1 ++ false :: p.2)
      (fun p => p) id (fun _ => rfl) (fun _ => rfl) pairIn_polyTime) padB_polyTime

/-! ### values (the little-endian `ν` of the succinct-tableau rows) -/

def nu (l : List Bool) : ℕ := l.foldr (fun bit acc => 2 * acc + if bit = true then 1 else 0) 0

theorem nu_replicate_false (k : ℕ) : nu (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [nu, List.replicate_succ] at ih ⊢; exact ih

theorem nu_append_false (A : List Bool) (k : ℕ) : nu (A ++ List.replicate k false) = nu A := by
  induction A with
  | nil => simpa [nu] using nu_replicate_false k
  | cons x A ih => simp only [nu, List.cons_append, List.foldr_cons] at ih ⊢; rw [ih]

theorem nu_padTo (I A : List Bool) (h : A.length ≤ I.length) : nu (padTo I A) = nu A := by
  rw [padTo_of_le _ _ h, nu_append_false]

theorem nu_bits (m : ℕ) : nu (Nat.bits m) = m := by
  induction m using Nat.binaryRec with
  | zero => simp [nu]
  | bit b k ih =>
    rcases Nat.eq_zero_or_pos (Nat.bit b k) with h0 | hpos
    · rw [h0]; simp [nu]
    · rw [Nat.bits_append_bit _ _ (fun hk => by subst hk; cases b <;> simp_all [Nat.bit])]
      simp only [nu, List.foldr_cons] at ih ⊢
      rw [ih]; cases b <;> simp [Nat.bit] <;> omega

/-- The index form used by `idx`: `Nat.bits m` padded to the length of `I` has value `m`
whenever it fits. -/
theorem nu_padTo_bits (I : List Bool) (m : ℕ) (h : (Nat.bits m).length ≤ I.length) :
    nu (padTo I (Nat.bits m)) = m := by
  rw [nu_padTo _ _ h, nu_bits]

end TMC.Pad

#print axioms TMC.Pad.pad_polyTime
#print axioms TMC.Pad.nu_padTo_bits
