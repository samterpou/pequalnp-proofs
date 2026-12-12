import PEqualNP.TMC.ZipN

/-! Two-stream lockstep transducers with a final selection: emit one bit stream onto stack 5
and another onto stack 2, then keep one of them (by the final state), normalize it, output it. -/

namespace TMC.ZipSel
open TMC Prog TMC.Add TMC.ZipNat TMC.Cmp TMC.ZipN

variable (stp o1 o2 : Bool → Bool → Bool → Bool) (sel : Bool → Bool)

def leafS (x y c : Bool) : BB 6 :=
  pushL 5 [true, o1 c x y] (pushL 2 [true, o2 c x y]
    (if stp c x y then TMC.B.pushC 4 true cont else cont))

def bodyS : BB 6 := withTok 3 fun x => withTok 0 fun y => withCarry fun c => leafS stp o1 o2 x y c

theorem leafS_run (x y c : Bool) (A B : List Bool) (s4 Q P : List Bool) (v : Option Bool)
    (h4 : s4 = []) :
    Blk.run (leafS stp o1 o2 x y c) (v, mk (pairs B ++ [false]) [] Q (pairs A ++ [false]) s4 P) =
      (accOf A B, mk (pairs B ++ [false]) [] (o2 c x y :: true :: Q) (pairs A ++ [false])
        (cst (stp c x y)) (o1 c x y :: true :: P)) := by
  subst h4
  simp only [leafS, run_pushL]
  have e : Function.update (Function.update (mk (pairs B ++ [false]) [] Q (pairs A ++ [false]) [] P) 5
      ([true, o1 c x y].reverse ++ mk (pairs B ++ [false]) [] Q (pairs A ++ [false]) [] P 5)) 2
      ([true, o2 c x y].reverse ++ Function.update (mk (pairs B ++ [false]) [] Q (pairs A ++ [false]) [] P) 5
        ([true, o1 c x y].reverse ++ mk (pairs B ++ [false]) [] Q (pairs A ++ [false]) [] P 5) 2) =
      mk (pairs B ++ [false]) [] (o2 c x y :: true :: Q) (pairs A ++ [false]) [] (o1 c x y :: true :: P) := by
    funext k; fin_cases k <;> simp [Function.update_apply, mk]
  rw [e]
  cases hs : stp c x y
  · simp only [ite_false, Bool.false_eq_true]
    rw [cont_run]; rfl
  · simp only [ite_true, TMC.B.pushC, Blk.run]
    have e2 : Function.update (mk (pairs B ++ [false]) [] (o2 c x y :: true :: Q) (pairs A ++ [false]) []
          (o1 c x y :: true :: P)) 4
        (true :: mk (pairs B ++ [false]) [] (o2 c x y :: true :: Q) (pairs A ++ [false]) []
          (o1 c x y :: true :: P) 4) =
        mk (pairs B ++ [false]) [] (o2 c x y :: true :: Q) (pairs A ++ [false]) [true] (o1 c x y :: true :: P) := by
      funext k; fin_cases k <;> simp [Function.update_apply, mk]
    rw [e2, cont_run]; rfl

theorem bodyS_run (A B : List Bool) (c : Bool) (Q P : List Bool) (h : A ≠ [] ∨ B ≠ [])
    (v : Option Bool) :
    Blk.run (bodyS stp o1 o2) (v, mk (pairs B ++ [false]) [] Q (pairs A ++ [false]) (cst c) P) =
      (accOf A.tail B.tail, mk (pairs B.tail ++ [false]) [] (o2 c (hd0 A) (hd0 B) :: true :: Q)
        (pairs A.tail ++ [false]) (cst (stp c (hd0 A) (hd0 B))) (o1 c (hd0 A) (hd0 B) :: true :: P)) := by
  have rA : ∀ (k : Bool → BB 6) (S : BS 6) (v : Option Bool), S 3 = pairs A ++ [false] →
      Blk.run (withTok 3 k) (v, S) = Blk.run (k (hd0 A)) (if A = [] then some false else some (hd0 A),
        if A = [] then S else Function.update S 3 (pairs A.tail ++ [false])) := by
    intro k S v hS
    rcases A with _ | ⟨x, t⟩
    · simp [withTok, TMC.B.peekA, Blk.run, hS, accSat, hd0]
    · cases x <;> simp [withTok, TMC.B.peekA, TMC.B.popA, Blk.run, hS, accSat, hd0, Function.update_apply]
  have rB : ∀ (k : Bool → BB 6) (S : BS 6) (v : Option Bool), S 0 = pairs B ++ [false] →
      Blk.run (withTok 0 k) (v, S) = Blk.run (k (hd0 B)) (if B = [] then some false else some (hd0 B),
        if B = [] then S else Function.update S 0 (pairs B.tail ++ [false])) := by
    intro k S v hS
    rcases B with _ | ⟨y, u⟩
    · simp [withTok, TMC.B.peekA, Blk.run, hS, accSat, hd0]
    · cases y <;> simp [withTok, TMC.B.peekA, TMC.B.popA, Blk.run, hS, accSat, hd0, Function.update_apply]
  have rC : ∀ (k : Bool → BB 6) (S : BS 6) (v : Option Bool), S 4 = cst c →
      Blk.run (withCarry k) (v, S) = Blk.run (k c) (if c then some true else none,
        Function.update S 4 []) := by
    intro k S v hS
    cases c
    · simp [withCarry, TMC.B.peekA, Blk.run, hS, accSat, cst]
      congr 2; funext k; by_cases hk : k = 4
      · subst hk; simp [hS, cst]
      · simp [Function.update_apply, hk]
    · simp [withCarry, TMC.B.peekA, TMC.B.popA, Blk.run, hS, accSat, cst]
  simp only [bodyS]
  rw [rA _ _ _ (by simp [mk])]
  rw [rB _ _ _ (by split_ifs <;> simp [mk, Function.update_apply])]
  rw [rC _ _ _ (by split_ifs <;> simp [mk, Function.update_apply])]
  have hstk : Function.update
      (if B = [] then
        (if A = [] then mk (pairs B ++ [false]) [] Q (pairs A ++ [false]) (cst c) P
          else Function.update (mk (pairs B ++ [false]) [] Q (pairs A ++ [false]) (cst c) P) 3
            (pairs A.tail ++ [false]))
        else Function.update
          (if A = [] then mk (pairs B ++ [false]) [] Q (pairs A ++ [false]) (cst c) P
            else Function.update (mk (pairs B ++ [false]) [] Q (pairs A ++ [false]) (cst c) P) 3
              (pairs A.tail ++ [false])) 0 (pairs B.tail ++ [false])) 4 [] =
      mk (pairs B.tail ++ [false]) [] Q (pairs A.tail ++ [false]) [] P := by
    funext k
    by_cases hA : A = [] <;> by_cases hB : B = [] <;> fin_cases k <;>
      simp [mk, Function.update_apply, hA, hB]
  rw [hstk, leafS_run stp o1 o2 _ _ _ A.tail B.tail [] Q P _ rfl]

theorem obits_succ' (o : Bool → Bool → Bool → Bool) (A B : List Bool) (i : ℕ) :
    (pairs (obits stp o A B (i + 1))).reverse =
      o (st stp A B i) (hd0 (A.drop i)) (hd0 (B.drop i)) :: true :: (pairs (obits stp o A B i)).reverse := by
  simp [obits, List.range_succ, pairs_append]

theorem loopS_run (A B : List Bool) :
    Run (.whil (accSat id) (.blk (bodyS stp o1 o2)) : BP 6)
      (accOf A B, mk (pairs B ++ [false]) [] [] (pairs A ++ [false]) (cst false) [])
      (some false, mk [false] [] (pairs (obits stp o2 A B (max A.length B.length))).reverse [false]
        (cst (st stp A B (max A.length B.length)))
        (pairs (obits stp o1 A B (max A.length B.length))).reverse)
      ((∑ i ∈ Finset.range (max A.length B.length), (1 + 1)) + 1) := by
  let N := max A.length B.length
  let F : ℕ → Option Bool × BS 6 := fun i =>
    (accOf (A.drop i) (B.drop i), mk (pairs (B.drop i) ++ [false]) [] (pairs (obits stp o2 A B i)).reverse
      (pairs (A.drop i) ++ [false]) (cst (st stp A B i)) (pairs (obits stp o1 A B i)).reverse)
  have key := Run.whil_iter (c := accSat id) (body := .blk (bodyS stp o1 o2)) N F (fun _ => 1)
    (fun i hi => by
      have hne : A.drop i ≠ [] ∨ B.drop i ≠ [] := by
        by_cases hA : i < A.length
        · left; simp; omega
        · right; simp; omega
      have h' : i < A.length ∨ i < B.length := by simp only [N] at hi; omega
      refine ⟨by simp [F, accOf, accSat, h'], ?_⟩
      refine Run.reto (Run.blk _ (F i)) ?_
      simp only [F]
      rw [bodyS_run _ _ _ _ _ _ _ _ hne, List.tail_drop, List.tail_drop, obits_succ', obits_succ']
      rfl)
    (by simp [F, N, accOf, accSat])
  have h0 : F 0 = (accOf A B, mk (pairs B ++ [false]) [] [] (pairs A ++ [false]) (cst false) []) := by
    simp [F, st, obits]
  rw [← h0]
  refine Run.reto key ?_
  have hA : A.drop N = [] := List.drop_eq_nil_of_le (le_max_left _ _)
  have hB : B.drop N = [] := List.drop_eq_nil_of_le (le_max_right _ _)
  simp only [F, hA, hB]
  exact Prod.ext (by simp [accOf]) (by simp [N])

/-- keep stream `a`, discard stream `b`, normalize `a` and move it to the output. -/
def pick (a b : Fin 6) : BP 6 :=
  .seq (moveTo b []) (.seq (.blk (TMC.B.peekA a .done))
    (.seq (.whil (accSat (fun b => !b)) (.blk (stripB a))) (moveTo a [1])))

theorem pick_run (a b : Fin 6) (hab : a ≠ b) (ha1 : a ≠ 1) (hb1 : b ≠ 1) (R : List Bool) (v : Option Bool)
    (S : BS 6) (hSa : S a = (pairs R).reverse) (hS1 : S 1 = [false])
    (hz : ∀ k, k ≠ a → k ≠ b → k ≠ 1 → S k = []) :
    ∃ t, t ≤ 2 * (S b).length + 6 * R.length + 6 ∧
      Run (pick a b) (v, S) (none, fun k => if k = 1 then pairs (norm R) ++ [false] else []) t := by
  have h1 := moveTo_run b [] (by simp) (by simp) v S
  let S1 := moveToS b [] S
  have hS1a : S1 a = (pairs R).reverse := by simp [S1, moveToS, hab, hSa]
  have h2 := Run.blk (TMC.B.peekA a .done : BB 6) (none, S1)
  have e2 : Blk.run (TMC.B.peekA a .done : BB 6) (none, S1) = ((S1 a).head?, S1) := rfl
  rw [e2] at h2
  obtain ⟨v3, t3, ht3, h3⟩ := strip_run a R.reverse S1 (by rw [hS1a, pairs_reverse])
  have hnorm : (R.reverse.dropWhile (fun b => !b)).flatMap (fun x => [x, true]) = (pairs (norm R)).reverse := by
    rw [pairs_reverse]; unfold ZipN.norm; rw [List.reverse_reverse]
  rw [hnorm] at h3
  have h4 := moveTo_run a [1] (by simp [ha1]) (by simp) v3 (Function.update S1 a (pairs (norm R)).reverse)
  refine ⟨_, ?_, Run.seq h1 (Run.seq h2 (Run.seq h3 (Run.reto h4 ?_)))⟩
  · have hnl : (norm R).length ≤ R.length := by
      simp only [ZipN.norm, List.length_reverse]
      exact (List.length_dropWhile_le _ _).trans (by simp)
    simp at ht3 ⊢
    omega
  · congr 1
    funext k
    by_cases hk1 : k = 1
    · subst hk1
      simp [moveToS, Ne.symm ha1, S1, Ne.symm hb1, hS1, Function.update_apply]
    · by_cases hka : k = a
      · subst hka; simp [moveToS, hk1]
      · by_cases hkb : k = b
        · subst hkb; simp [moveToS, hk1, hka, S1, Function.update_apply]
        · simp [moveToS, hk1, hka, hkb, S1, Function.update_apply, hz k hka hkb hk1]

def preS : BP 6 :=
  .seq (.blk (TMC.B.pushC 2 false .done)) (.seq (movePairs 0 [2]) (.seq (.blk (TMC.B.pushC 3 false .done))
    (.seq (movePairs 2 [3]) (.seq (.blk cont) (.whil (accSat id) (.blk (bodyS stp o1 o2)))))))

theorem preS_run (A B : List Bool) :
    ∃ t, t ≤ 4 * A.length + 2 * max A.length B.length + 10 ∧
    Run (preS stp o1 o2) (none, mk (pairs A ++ false :: (pairs B ++ [false])) [] [] [] [] [])
      (some false, mk [false] [] (pairs (obits stp o2 A B (max A.length B.length))).reverse [false]
        (cst (st stp A B (max A.length B.length)))
        (pairs (obits stp o1 A B (max A.length B.length))).reverse) t := by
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
  have h6 := loopS_run stp o1 o2 A B
  rw [show cst false = [] from rfl] at h6
  refine ⟨_, ?_, Run.seq h1 (Run.seq h2 (Run.seq h3 (Run.seq h4 (Run.seq h5 h6))))⟩
  simp only [mk, Finset.sum_const, Finset.card_range, smul_eq_mul] at *
  simp
  omega

def finS : BB 6 :=
  withCarry fun c => TMC.B.popA 3 (TMC.B.popA 0
    (TMC.B.pushC 1 false (.load (fun _ => some (sel c)) .done)))

theorem finS_run (c : Bool) (Q P : List Bool) :
    Blk.run (finS sel) (some false, mk [false] [] Q [false] (cst c) P) =
      (some (sel c), mk [] [false] Q [] [] P) := by
  cases c <;>
  · simp only [finS, withCarry, TMC.B.peekA, TMC.B.popA, TMC.B.pushC, Blk.run, cst, mk, accSat]
    simp
    funext k; fin_cases k <;> simp [Function.update_apply]

def progS : BP 6 :=
  .seq (preS stp o1 o2) (.seq (.blk (finS sel)) (.ite (accSat id) (pick 5 2) (pick 2 5)))

theorem progS_run (A B : List Bool) :
    ∃ t, t ≤ 4 * A.length + 12 * max A.length B.length + 20 ∧
    Run (progS stp o1 o2 sel) (none, mk (pairs A ++ false :: (pairs B ++ [false])) [] [] [] [] [])
      (none, mk [] (pairs (norm (if sel (st stp A B (max A.length B.length))
        then obits stp o1 A B (max A.length B.length) else obits stp o2 A B (max A.length B.length))) ++ [false])
        [] [] [] []) t := by
  obtain ⟨t1, ht1, h1⟩ := preS_run stp o1 o2 A B
  have h2 := Run.blk (finS sel) (some false, mk [false] [] (pairs (obits stp o2 A B (max A.length B.length))).reverse
    [false] (cst (st stp A B (max A.length B.length))) (pairs (obits stp o1 A B (max A.length B.length))).reverse)
  rw [finS_run] at h2
  have hl1 : (obits stp o1 A B (max A.length B.length)).length = max A.length B.length := by simp [obits]
  have hl2 : (obits stp o2 A B (max A.length B.length)).length = max A.length B.length := by simp [obits]
  cases hc : sel (st stp A B (max A.length B.length))
  · rw [hc] at h2
    obtain ⟨t3, ht3, h3⟩ := pick_run 2 5 (by decide) (by decide) (by decide)
      (obits stp o2 A B (max A.length B.length)) (some false)
      (mk [] [false] (pairs (obits stp o2 A B (max A.length B.length))).reverse [] []
        (pairs (obits stp o1 A B (max A.length B.length))).reverse) (by simp [mk]) (by simp [mk])
      (fun k h1 h2 h3 => by fin_cases k <;> simp_all [mk])
    refine ⟨_, ?_, Run.seq h1 (Run.seq h2 (Run.ite_f (by simp [accSat]) (Run.reto h3 ?_)))⟩
    · simp [mk] at ht3 ⊢; omega
    · simp only [Bool.false_eq_true, ite_false]
      congr 1; funext k; fin_cases k <;> simp [mk] <;> rfl
  · rw [hc] at h2
    obtain ⟨t3, ht3, h3⟩ := pick_run 5 2 (by decide) (by decide) (by decide)
      (obits stp o1 A B (max A.length B.length)) (some true)
      (mk [] [false] (pairs (obits stp o2 A B (max A.length B.length))).reverse [] []
        (pairs (obits stp o1 A B (max A.length B.length))).reverse) (by simp [mk]) (by simp [mk])
      (fun k h1 h2 h3 => by fin_cases k <;> simp_all [mk])
    refine ⟨_, ?_, Run.seq h1 (Run.seq h2 (Run.ite_t (by simp [accSat]) (Run.reto h3 ?_)))⟩
    · simp [mk] at ht3 ⊢; omega
    · simp only [ite_true]
      congr 1; funext k; fin_cases k <;> simp [mk] <;> rfl

/-- **Two-stream select transducers are polynomial-time `encodeNat` maps.** -/
theorem zipSel_polyTime (f : ℕ × ℕ → ℕ)
    (hf : ∀ p : ℕ × ℕ, f p =
      if sel (st stp (Nat.bits p.1) (Nat.bits p.2) (max (Nat.bits p.1).length (Nat.bits p.2).length))
      then val (obits stp o1 (Nat.bits p.1) (Nat.bits p.2) (max (Nat.bits p.1).length (Nat.bits p.2).length))
      else val (obits stp o2 (Nat.bits p.1) (Nat.bits p.2) (max (Nat.bits p.1).length (Nat.bits p.2).length))) :
    PEqualNP.Library.ComputableInPolyTime
      (fun p : ℕ × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.1 ++ PEqualNP.CircuitLowerBounds.encodeNat p.2)
      PEqualNP.CircuitLowerBounds.encodeNat f := by
  refine computableInPolyTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ (progS stp o1 o2 sel) 0 1 none
    (Equiv.refl _) (Equiv.refl _) (Polynomial.C 10 * Polynomial.X + Polynomial.C 40) (fun p => ?_)
  obtain ⟨t, ht, hr⟩ := progS_run stp o1 o2 sel (Nat.bits p.1) (Nat.bits p.2)
  refine ⟨t, ?_, ?_⟩
  · simp [PEqualNP.CircuitLowerBounds.encodeNat] at ht ⊢
    have h1 : (pairs (Nat.bits p.1)).length = 2 * (Nat.bits p.1).length := length_pairs _
    have h2 : (pairs (Nat.bits p.2)).length = 2 * (Nat.bits p.2).length := length_pairs _
    simp [pairs] at h1 h2
    omega
  · simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1]
    have hout : ∀ R, PEqualNP.CircuitLowerBounds.encodeNat (val R) = pairs (norm R) ++ [false] := by
      intro R; show pairs (Nat.bits _) ++ [false] = _; rw [bits_val_norm]
    rw [hf]
    split_ifs with hs
    · rw [hout]; convert hr using 3 <;> simp [hs, PEqualNP.CircuitLowerBounds.encodeNat, pairs]
    · rw [hout]; convert hr using 3 <;> simp [hs, PEqualNP.CircuitLowerBounds.encodeNat, pairs]

/-- `zipSel_polyTime` with its step bound kept explicit. -/
theorem zipSel_time (f : ℕ × ℕ → ℕ)
    (hf : ∀ p : ℕ × ℕ, f p =
      if sel (st stp (Nat.bits p.1) (Nat.bits p.2) (max (Nat.bits p.1).length (Nat.bits p.2).length))
      then val (obits stp o1 (Nat.bits p.1) (Nat.bits p.2) (max (Nat.bits p.1).length (Nat.bits p.2).length))
      else val (obits stp o2 (Nat.bits p.1) (Nat.bits p.2) (max (Nat.bits p.1).length (Nat.bits p.2).length))) :
    PEqualNP.Library.ComputableInTime
      (fun p : ℕ × ℕ => PEqualNP.CircuitLowerBounds.encodeNat p.1 ++ PEqualNP.CircuitLowerBounds.encodeNat p.2)
      PEqualNP.CircuitLowerBounds.encodeNat f (fun n => 10 * n + 40) := by
  refine computableInTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ (progS stp o1 o2 sel) 0 1 none
    (Equiv.refl _) (Equiv.refl _) (fun n => 10 * n + 40) (fun p => ?_)
  obtain ⟨t, ht, hr⟩ := progS_run stp o1 o2 sel (Nat.bits p.1) (Nat.bits p.2)
  refine ⟨t, ?_, ?_⟩
  · simp [PEqualNP.CircuitLowerBounds.encodeNat] at ht ⊢
    have h1 : (pairs (Nat.bits p.1)).length = 2 * (Nat.bits p.1).length := length_pairs _
    have h2 : (pairs (Nat.bits p.2)).length = 2 * (Nat.bits p.2).length := length_pairs _
    simp [pairs] at h1 h2
    omega
  · simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1]
    have hout : ∀ R, PEqualNP.CircuitLowerBounds.encodeNat (val R) = pairs (norm R) ++ [false] := by
      intro R; show pairs (Nat.bits _) ++ [false] = _; rw [bits_val_norm]
    rw [hf]
    split_ifs with hs
    · rw [hout]; convert hr using 3 <;> simp [hs, PEqualNP.CircuitLowerBounds.encodeNat, pairs]
    · rw [hout]; convert hr using 3 <;> simp [hs, PEqualNP.CircuitLowerBounds.encodeNat, pairs]

end TMC.ZipSel
