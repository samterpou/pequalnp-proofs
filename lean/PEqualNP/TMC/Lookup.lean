import PEqualNP.TMC.Split

/-! # Looking up a bit: `(x, P) ↦ x.getD P false`

A binary down-counter (`decP`, in place on `Nat.bits`) walks `x`; the walk stops after
`min P |x|` steps, so it is polynomial even when `P` is exponentially large.
-/

namespace TMC.Lookup
open TMC Prog TMC.Add TMC.ZipNat TMC.Conv TMC.Pad PEqualNP.CircuitLowerBounds

/-! ### decrement on normalized bit lists -/

/-- What `decP` does to a raw little-endian list. -/
def decF (D : List Bool) : List Bool :=
  List.replicate (D.takeWhile (fun b => !b)).length true ++
    (if (D.dropWhile (fun b => !b)).tail = [] then [] else false :: (D.dropWhile (fun b => !b)).tail)

theorem decF_false (L : List Bool) : decF (false :: L) = true :: decF L := by
  simp [decF, List.replicate_succ]

theorem decF_inc : ∀ D : List Bool, D.getLast? ≠ some false → decF (NatOps.inc D) = D
  | [], _ => by simp [decF, NatOps.inc]
  | false :: t, h => by
      have ht : t ≠ [] := by rintro rfl; simp at h
      simp [decF, NatOps.inc, ht]
  | true :: t, h => by
      have h' : t.getLast? ≠ some false := by
        cases t with
        | nil => simp
        | cons y u => simpa [List.getLast?_cons_cons] using h
      simp only [NatOps.inc]
      rw [decF_false, decF_inc t h']

theorem bits_getLast (m : ℕ) : (Nat.bits m).getLast? ≠ some false := by
  induction m using Nat.binaryRec with
  | zero => simp
  | bit b k ih =>
    rcases Nat.eq_zero_or_pos (Nat.bit b k) with h0 | hpos
    · rw [h0]; simp
    · have hk : k ≠ 0 ∨ b = true := by
        by_contra hc; push_neg at hc; obtain ⟨rfl, hb⟩ := hc; simp [hb] at hpos
      rw [Nat.bits_append_bit _ _ (fun hk0 => by rcases hk with h | h <;> simp_all)]
      cases h : Nat.bits k with
      | nil =>
        have : k = 0 := by
          have := nu_bits k; rw [h] at this; simpa [nu] using this.symm
        rcases hk with hk | hb
        · exact absurd this hk
        · simp [hb]
      | cons y u => rw [h] at ih; simpa [List.getLast?_cons_cons] using ih

theorem decF_bits (m : ℕ) : decF (Nat.bits (m + 1)) = Nat.bits m := by
  rw [NatOps.bits_succ, decF_inc _ (bits_getLast m)]

/-! ### the decrement machine -/

variable {n : ℕ}

def dlB (X T : Fin n) : BB n := TMC.B.popA X (TMC.B.pushC T true (TMC.B.peekA X .done))

theorem dlL_run (X T : Fin n) (hXT : X ≠ T) : ∀ (D : List Bool) (S : BS n), S X = D →
    ∃ t, t ≤ 2 * D.length + 1 ∧
      Run (.whil (accSat (fun b => !b)) (.blk (dlB X T)) : BP n) ((S X).head?, S)
        ((D.dropWhile (fun b => !b)).head?, Function.update (Function.update S X (D.dropWhile (fun b => !b))) T
          (List.replicate (D.takeWhile (fun b => !b)).length true ++ S T)) t
  | [], S, h => ⟨1, le_refl _, by
      refine Run.reto (Run.whil_f (by simp [h, accSat])) ?_
      simp only [List.dropWhile_nil, List.takeWhile_nil, List.length_nil, List.replicate_zero,
        List.nil_append, h, List.head?_nil]
      rw [upd_self_of S X [] h, Function.update_eq_self]⟩
  | true :: D, S, h => ⟨1, by simp, by
      refine Run.reto (Run.whil_f (by simp [h, accSat])) ?_
      simp only [List.dropWhile_cons, List.takeWhile_cons, Bool.not_true, Bool.false_eq_true, ite_false,
        List.length_nil, List.replicate_zero, List.nil_append, h]
      rw [upd_self_of S X _ h, Function.update_eq_self]⟩
  | false :: D, S, h => by
      let S' := Function.update (Function.update S X D) T (true :: S T)
      obtain ⟨t', ht', hr⟩ := dlL_run X T hXT D S' (by simp [S', Function.update_apply, hXT])
      refine ⟨1 + t' + 1, by simp; omega, ?_⟩
      have hb : Blk.run (dlB X T) ((S X).head?, S) = ((S' X).head?, S') := by
        simp only [dlB, TMC.B.popA, TMC.B.pushC, TMC.B.peekA, Blk.run, h]
        congr 1
        · simp [S', Function.update_apply, hXT]
        · funext k; simp only [S', Function.update_apply]; split_ifs <;> simp_all
      have e : Function.update (Function.update S' X (D.dropWhile (fun b => !b))) T
            (List.replicate (D.takeWhile (fun b => !b)).length true ++ S' T) =
          Function.update (Function.update S X ((false :: D).dropWhile (fun b => !b))) T
            (List.replicate ((false :: D).takeWhile (fun b => !b)).length true ++ S T) := by
        funext k; simp only [S', Function.update_apply]
        split_ifs <;> simp_all [List.replicate_succ']
      rw [← e]
      simp only [List.dropWhile_cons, Bool.not_false, ite_true]
      exact Run.whil_t (by simp [h, accSat]) (hb ▸ Run.blk _ _) hr

/-- pop the first `true`; if the list is now nonempty, push `false` back. -/
def dtB (X : Fin n) : BB n :=
  TMC.B.popA X (TMC.B.peekA X (.branch full (TMC.B.pushC X false .done) .done))

def decP (X T : Fin n) : BP n :=
  .seq (.blk (TMC.B.peekA X .done)) (.seq (.whil (accSat (fun b => !b)) (.blk (dlB X T)))
    (.seq (.blk (dtB X)) (moveTo T [X])))

theorem decP_run (X T : Fin n) (hXT : X ≠ T) (v : Option Bool) (S : BS n) (hT : S T = []) :
    ∃ t, t ≤ 4 * (S X).length + 6 ∧
      Run (decP X T) (v, S) (none, Function.update S X (decF (S X))) t := by
  obtain ⟨D, hD⟩ : ∃ D, S X = D := ⟨_, rfl⟩
  rw [hD]
  have h1 := Run.blk (TMC.B.peekA X .done : BB n) (v, S)
  have e1 : Blk.run (TMC.B.peekA X .done : BB n) (v, S) = ((S X).head?, S) := by
    simp [TMC.B.peekA, Blk.run]
  rw [e1] at h1
  obtain ⟨t2, ht2, h2⟩ := dlL_run X T hXT D S hD
  set E := D.dropWhile (fun b => !b) with hE
  set k := (D.takeWhile (fun b => !b)).length with hk
  set S2 := Function.update (Function.update S X E) T (List.replicate k true ++ S T) with hS2
  have h3 := Run.blk (dtB X) (E.head?, S2)
  set S3 := Function.update (Function.update S X (if E.tail = [] then [] else false :: E.tail)) T
    (List.replicate k true) with hS3
  have e3 : Blk.run (dtB X) (E.head?, S2) = ((E.tail).head?, S3) := by
    simp only [dtB, TMC.B.popA, TMC.B.peekA, TMC.B.pushC, Blk.run]
    have hX2 : S2 X = E := by simp [hS2, Function.update_apply, hXT]
    rw [hX2]
    cases hEt : E.tail with
    | nil =>
      simp only [Function.update_apply, full, List.head?_nil, Option.isSome_none, cond_false]
      refine Prod.ext (by simp [hS2, hXT]) ?_
      funext j; by_cases hj : j = X <;> by_cases hj2 : j = T <;> simp_all [Function.update_apply]
    | cons y u =>
      simp only [Function.update_apply, full, List.head?_cons, Option.isSome_some, cond_true]
      refine Prod.ext (by simp [hS2, hXT]) ?_
      funext j; by_cases hj : j = X <;> by_cases hj2 : j = T <;> simp_all [Function.update_apply]
  rw [e3] at h3
  have h4 := moveTo_run T [X] (by simp [hXT.symm]) (by simp) ((E.tail).head?) S3
  have e4 : moveToS T [X] S3 = Function.update S X (decF D) := by
    funext j; simp only [moveToS, hS3, Function.update_apply, List.mem_singleton, decF, ← hE, ← hk]
    split_ifs <;> simp_all
  rw [e4] at h4
  refine ⟨_, ?_, Run.seq h1 (Run.seq h2 (Run.seq h3 h4))⟩
  have l1 : k ≤ D.length := by rw [hk]; exact (List.takeWhile_prefix _).length_le
  simp [hS3, hXT.symm]
  omega

theorem bits_len_mono {a b : ℕ} (h : a ≤ b) : (Nat.bits a).length ≤ (Nat.bits b).length := by
  rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len]; exact Nat.size_le_size h

theorem bits_succ_ne (m : ℕ) : Nat.bits (m + 1) ≠ [] := by
  intro h; have := nu_bits (m + 1); rw [h] at this; simp [nu] at this

/-! ### walking `x` with the counter -/

/-- accumulator after a check: continue iff `x` is not exhausted and the counter is nonzero. -/
def ckB : BB 6 := TMC.B.peekA 0 (.branch (accSat id) (TMC.B.peekA 4 .done) (TMC.B.clr .done))

def walkL : BP 6 :=
  .whil full (.seq (.blk (TMC.B.popA 0 (TMC.B.popA 0 .done))) (.seq (decP 4 5) (.blk ckB)))

theorem ckB_run (x : List Bool) (m : ℕ) (v : Option Bool) (S : BS 6) (h0 : S 0 = pairs x ++ [false])
    (h4 : S 4 = Nat.bits m) :
    Blk.run ckB (v, S) = ((if x = [] then none else (Nat.bits m).head?), S) := by
  cases x with
  | nil => simp [ckB, TMC.B.peekA, TMC.B.clr, Blk.run, h0, pairs, accSat]
  | cons b t => simp [ckB, TMC.B.peekA, Blk.run, h0, h4, pairs, accSat]

theorem walk_run : ∀ (x : List Bool) (m : ℕ) (S : BS 6), S 0 = pairs x ++ [false] → S 4 = Nat.bits m →
    S 5 = [] →
    ∃ t, t ≤ x.length * (4 * (Nat.bits m).length + 12) + 1 ∧
      Run walkL ((if x = [] then none else (Nat.bits m).head?), S)
        (none, Function.update (Function.update S 0 (pairs (x.drop m) ++ [false])) 4
          (Nat.bits (m - x.length))) t
  | [], m, S, h0, h4, _ => ⟨1, by simp, by
      refine Run.reto (Run.whil_f (by simp [full])) ?_
      simp only [List.drop_nil, List.length_nil, Nat.sub_zero]
      rw [upd_self_of S 0 _ (by simpa [pairs] using h0), upd_self_of S 4 _ h4]; simp⟩
  | b :: x, 0, S, h0, h4, _ => ⟨1, by simp, by
      refine Run.reto (Run.whil_f (by simp [full])) ?_
      simp only [List.drop_zero, Nat.zero_sub]
      rw [upd_self_of S 0 _ h0, upd_self_of S 4 _ h4]; simp⟩
  | b :: x, m + 1, S, h0, h4, h5 => by
      have h0' : S 0 = true :: b :: (pairs x ++ [false]) := by simpa [pairs] using h0
      let S1 := Function.update S 0 (pairs x ++ [false])
      have h1 := Run.blk (TMC.B.popA 0 (TMC.B.popA 0 .done) : BB 6) ((Nat.bits (m + 1)).head?, S)
      have e1 : Blk.run (TMC.B.popA 0 (TMC.B.popA 0 .done) : BB 6) ((Nat.bits (m + 1)).head?, S) = (some b, S1) := by
        simp only [TMC.B.popA, Blk.run]
        refine Prod.ext (by simp [h0']) ?_
        funext k; simp only [S1, Function.update_apply]; split_ifs <;> simp_all
      rw [e1] at h1
      obtain ⟨t2, ht2, h2⟩ := decP_run (4 : Fin 6) 5 (by decide) (some b) S1 (by simp [S1, h5])
      have hS14 : S1 4 = Nat.bits (m + 1) := by simp [S1, h4]
      rw [hS14, decF_bits] at h2
      rw [hS14] at ht2
      let S2 := Function.update S1 4 (Nat.bits m)
      have h3 := Run.blk ckB (none, S2)
      rw [ckB_run x m none S2 (by simp [S2, S1]) (by simp [S2])] at h3
      obtain ⟨t4, ht4, h4'⟩ := walk_run x m S2 (by simp [S2, S1]) (by simp [S2]) (by simp [S2, S1, h5])
      have e : Function.update (Function.update S2 0 (pairs (x.drop m) ++ [false])) 4 (Nat.bits (m - x.length)) =
          Function.update (Function.update S 0 (pairs ((b :: x).drop (m + 1)) ++ [false])) 4
            (Nat.bits (m + 1 - (b :: x).length)) := by
        simp only [List.drop_succ_cons, List.length_cons, Nat.add_sub_add_right]
        funext k; simp only [S2, S1, Function.update_apply]; split_ifs <;> simp_all
      rw [e] at h4'
      have hne : (Nat.bits (m + 1)).head?.isSome := by
        cases hb : Nat.bits (m + 1) with
        | nil => exact absurd hb (bits_succ_ne m)
        | cons y u => simp
      refine ⟨_, ?_, Run.whil_t (by simpa [full] using hne) (Run.seq h1 (Run.seq h2 h3)) h4'⟩
      have lm := bits_len_mono (Nat.le_succ m)
      simp only [List.length_cons]
      nlinarith

/-! ### the lookup machine -/

def finB : BB 6 :=
  TMC.B.popA 0 (.branch (accSat id) (TMC.B.popA 0 (TMC.B.pushA 1 .done)) (TMC.B.pushC 1 false .done))

theorem finB_run (D : List Bool) (v : Option Bool) (S : BS 6) (h0 : S 0 = pairs D ++ [false]) :
    ∃ v' W, W.length ≤ 2 * D.length + 1 ∧
      Blk.run finB (v, S) = (v', Function.update (Function.update S 0 W) 1 (D.head?.getD false :: S 1)) := by
  cases D with
  | nil =>
    refine ⟨some false, [], by simp, ?_⟩
    simp only [finB, TMC.B.popA, TMC.B.pushC, Blk.run, h0]
    simp [pairs, accSat]
  | cons c r =>
    refine ⟨some c, pairs r ++ [false], by simp [length_pairs], ?_⟩
    simp only [finB, TMC.B.popA, TMC.B.pushA, Blk.run, h0]
    simp [pairs, accSat]

def lkP : BP 6 :=
  .seq (.blk (TMC.B.pushC 2 false .done)) (.seq (movePairs 0 [2]) (.seq (moveTo 0 [3]) (.seq (moveTo 3 [4])
  (.seq (.blk (TMC.B.pushC 0 false .done)) (.seq (movePairs 2 [0]) (.seq (.blk ckB) (.seq walkL
  (.seq (.blk finB) (.seq (moveTo 0 []) (moveTo 4 []))))))))))

theorem lkP_run (x : List Bool) (m : ℕ) : ∃ t,
    t ≤ x.length * (4 * (Nat.bits m).length + 12) + 10 * x.length + 8 * (Nat.bits m).length + 30 ∧
    Run lkP (none, mk (pairs x ++ false :: Nat.bits m) [] [] [] [] [])
      (none, mk [] [x.getD m false] [] [] [] []) t := by
  set B := Nat.bits m with hB
  have h1 := Run.blk (TMC.B.pushC 2 false .done : BB 6) (none, mk (pairs x ++ false :: B) [] [] [] [] [])
  have e1 : Blk.run (TMC.B.pushC 2 false .done : BB 6) (none, mk (pairs x ++ false :: B) [] [] [] [] []) =
      (none, mk (pairs x ++ false :: B) [] [false] [] [] []) := by
    simp only [TMC.B.pushC, Blk.run]; congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e1] at h1
  have h2 := movePairs_run (0 : Fin 6) [2] (by simp) (by simp) x B none
    (mk (pairs x ++ false :: B) [] [false] [] [] []) (by simp [mk])
  have e2 : (fun k => if k = (0 : Fin 6) then B else if k ∈ [(2 : Fin 6)] then
      pairs x.reverse ++ mk (pairs x ++ false :: B) [] [false] [] [] [] k
      else mk (pairs x ++ false :: B) [] [false] [] [] [] k) = mk B [] (pairs x.reverse ++ [false]) [] [] [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e2] at h2
  have h3 := moveTo_run (0 : Fin 6) [3] (by simp) (by simp) none (mk B [] (pairs x.reverse ++ [false]) [] [] [])
  have e3 : moveToS (0 : Fin 6) [3] (mk B [] (pairs x.reverse ++ [false]) [] [] []) =
      mk [] [] (pairs x.reverse ++ [false]) B.reverse [] [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e3] at h3
  have h4 := moveTo_run (3 : Fin 6) [4] (by simp) (by simp) none (mk [] [] (pairs x.reverse ++ [false]) B.reverse [] [])
  have e4 : moveToS (3 : Fin 6) [4] (mk [] [] (pairs x.reverse ++ [false]) B.reverse [] []) =
      mk [] [] (pairs x.reverse ++ [false]) [] B [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e4] at h4
  have h5 := Run.blk (TMC.B.pushC 0 false .done : BB 6) (none, mk [] [] (pairs x.reverse ++ [false]) [] B [])
  have e5 : Blk.run (TMC.B.pushC 0 false .done : BB 6) (none, mk [] [] (pairs x.reverse ++ [false]) [] B []) =
      (none, mk [false] [] (pairs x.reverse ++ [false]) [] B []) := by
    simp only [TMC.B.pushC, Blk.run]; congr 1; funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e5] at h5
  have h6 := movePairs_run (2 : Fin 6) [0] (by simp) (by simp) x.reverse [] none
    (mk [false] [] (pairs x.reverse ++ [false]) [] B []) (by simp [mk])
  have e6 : (fun k => if k = (2 : Fin 6) then [] else if k ∈ [(0 : Fin 6)] then
      pairs x.reverse.reverse ++ mk [false] [] (pairs x.reverse ++ [false]) [] B [] k
      else mk [false] [] (pairs x.reverse ++ [false]) [] B [] k) = mk (pairs x ++ [false]) [] [] [] B [] := by
    funext k; fin_cases k <;> simp [mk]
  rw [e6] at h6
  have h7 := Run.blk ckB (none, mk (pairs x ++ [false]) [] [] [] B [])
  rw [ckB_run x m none _ (by simp [mk]) (by simp [mk, hB])] at h7
  obtain ⟨t8, ht8, h8⟩ := walk_run x m (mk (pairs x ++ [false]) [] [] [] B []) (by simp [mk]) (by simp [mk, hB]) (by simp [mk])
  rw [← hB] at h8 ht8
  have e8 : Function.update (Function.update (mk (pairs x ++ [false]) [] [] [] B []) 0 (pairs (x.drop m) ++ [false])) 4
      (Nat.bits (m - x.length)) = mk (pairs (x.drop m) ++ [false]) [] [] [] (Nat.bits (m - x.length)) [] := by
    funext k; fin_cases k <;> simp [mk, Function.update_apply]
  rw [e8] at h8
  obtain ⟨v9, W, lW, e9⟩ := finB_run (x.drop m) none (mk (pairs (x.drop m) ++ [false]) [] [] [] (Nat.bits (m - x.length)) [])
    (by simp [mk])
  have h9 := Run.blk finB (none, mk (pairs (x.drop m) ++ [false]) [] [] [] (Nat.bits (m - x.length)) [])
  rw [e9] at h9
  have hg : (x.drop m).head?.getD false = x.getD m false := by
    simp [List.head?_drop, List.getD_eq_getElem?_getD]
  have e9' : Function.update (Function.update (mk (pairs (x.drop m) ++ [false]) [] [] [] (Nat.bits (m - x.length)) []) 0 W) 1
      ((x.drop m).head?.getD false :: mk (pairs (x.drop m) ++ [false]) [] [] [] (Nat.bits (m - x.length)) [] 1) =
      mk W [x.getD m false] [] [] (Nat.bits (m - x.length)) [] := by
    funext k; fin_cases k <;> simp [mk, Function.update_apply, hg]
  rw [e9'] at h9
  have h10 := moveTo_run (0 : Fin 6) [] (by simp) (by simp) v9 (mk W [x.getD m false] [] [] (Nat.bits (m - x.length)) [])
  have e10 : moveToS (0 : Fin 6) [] (mk W [x.getD m false] [] [] (Nat.bits (m - x.length)) []) =
      mk [] [x.getD m false] [] [] (Nat.bits (m - x.length)) [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e10] at h10
  have h11 := moveTo_run (4 : Fin 6) [] (by simp) (by simp) none (mk [] [x.getD m false] [] [] (Nat.bits (m - x.length)) [])
  have e11 : moveToS (4 : Fin 6) [] (mk [] [x.getD m false] [] [] (Nat.bits (m - x.length)) []) =
      mk [] [x.getD m false] [] [] [] [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e11] at h11
  refine ⟨_, ?_, Run.seq h1 (Run.seq h2 (Run.seq h3 (Run.seq h4 (Run.seq h5 (Run.seq h6 (Run.seq h7
    (Run.seq h8 (Run.seq h9 (Run.seq h10 h11)))))))))⟩
  have ld : (x.drop m).length ≤ x.length := by simp
  have lb := bits_len_mono (Nat.sub_le m x.length)
  rw [← hB] at lb
  simp [mk]
  nlinarith

/-- **Bit lookup**: `(x, m) ↦ x.getD m false`, input `pairs x ++ false :: Nat.bits m`. Polynomial even
for exponentially large `m` (the walk stops when `x` is exhausted). -/
theorem lookup_polyTime : PEqualNP.Library.ComputableInPolyTime
    (fun p : List Bool × ℕ => pairs p.1 ++ false :: Nat.bits p.2) Computability.encodeBool
    (fun p => p.1.getD p.2 false) := by
  refine computableInPolyTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ lkP 0 1 none
    (Equiv.refl _) (Equiv.refl _) (Polynomial.C 4 * Polynomial.X ^ 2 + Polynomial.C 20 * Polynomial.X + Polynomial.C 31)
    (fun p => ?_)
  obtain ⟨t, ht, hr⟩ := lkP_run p.1 p.2
  simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1]
  refine ⟨t, ?_, hr⟩
  have : (pairs p.1).length = 2 * p.1.length := length_pairs _
  simp; nlinarith

end TMC.Lookup

#print axioms TMC.Lookup.lookup_polyTime
