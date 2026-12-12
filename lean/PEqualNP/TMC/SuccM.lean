import PEqualNP.TMC.Succ
import PEqualNP.TMC.Fst

/-! # Succinct tableau: the machines -/

namespace TMC.SuccM
open TMC.Pipeline TMC.Atoms TMC.NumKit TMC.Succ TMC.Pad PEqualNP.Library PEqualNP.CircuitLowerBounds

variable {P Q : ℕ × ℕ × ℕ → ℕ}

theorem nE : ComputableInPolyTime EB encodeNat (fun p : List Bool × List Bool => p.1.length) := TMC.Poly.lenB
theorem tE : ComputableInPolyTime EB encodeNat (fun p : List Bool × List Bool => nu p.2) := TMC.Poly.nuB
theorem wE : ComputableInPolyTime EB encodeNat (fun p : List Bool × List Bool => 2 ^ p.1.length) :=
  pow2B_polyTime
theorem cE (m : ℕ) : ComputableInPolyTime EB encodeNat (fun _ : List Bool × List Bool => m) := constN nE m

/-- address machine for read `l`. -/
theorem addrE (k q g : ℕ) (hP : ComputableInPolyTime TMC.Bridge.EU Nat.bits P)
    (hQ : ComputableInPolyTime TMC.Bridge.EU Nat.bits Q) (l : ℕ) :
    ComputableInPolyTime EB encodeNat (fun p : List Bool × List Bool => addr k q g P Q l p.1.length (nu p.2)) := by
  set B := q + 2 + k * (g + 3)
  by_cases h1 : l < q + 2
  · have h := addN (addN wE (mulN tE (cE B))) (cE l)
    convert h using 2 with p; simp [addr, h1, B]
  by_cases h2 : l < 2 * (q + 2)
  · have h := addN (addN wE (mulN (addN tE (cE 1)) (cE B))) (cE (l - (q + 2)))
    convert h using 2 with p; simp only [addr, h1, h2, if_false, if_true, B]
  by_cases h3 : l < 2 * (q + 2) + k * (g + 3)
  · have h := addN (addN wE (mulN tE (cE B))) (cE (q + 2 + (l - 2 * (q + 2))))
    convert h using 2 with p; simp only [addr, h1, h2, h3, if_false, if_true, B]
  by_cases h4 : l < 2 * (q + 2) + 2 * (k * (g + 3))
  · have h := addN (addN wE (mulN (subN (headN hQ ((l - 2 * (q + 2) - k * (g + 3)) / (g + 3))) (cE 1)) (cE B)))
      (cE (q + 2 + (l - 2 * (q + 2) - k * (g + 3))))
    convert h using 2 with p; simp only [addr, h1, h2, h3, h4, if_false, if_true, B]
  · have h := subN (headN hP 0) nE
    convert h using 2 with p; simp only [addr, h1, h2, h3, h4, if_false]

/-- `idx l`. -/
theorem idxE (k q g : ℕ) (hP : ComputableInPolyTime TMC.Bridge.EU Nat.bits P)
    (hQ : ComputableInPolyTime TMC.Bridge.EU Nat.bits Q) (l : ℕ) :
    ComputableInPolyTime encodePair (fun y : List Bool => y)
      (fun p : List Bool × List Bool => padTo p.2 (Nat.bits (addr k q g P Q l p.1.length (nu p.2)))) :=
  idxOf (addrE k q g hP hQ l)

theorem core_congr (k q g : ℕ) (δ : Fin (q + 2) → (Fin k → Fin (g + 3)) → Fin (q + 2) × (Fin k → Fin (g + 3)))
    (R R' : ℕ → Bool) (gt eqT z0 : Bool) (qz qz' : ℕ → Bool) (pltn plt inb : Bool)
    (hR : ∀ m < aR k q g, R m = R' m) (hq : ∀ j < k, qz j = qz' j) :
    core k q g δ R gt eqT z0 qz pltn plt inb = core k q g δ R' gt eqT z0 qz' pltn plt inb := by
  have haR : aR k q g = 2 * (q + 2) + 2 * (k * (g + 3)) + 1 := rfl
  have e0 : stD q R 0 = stD q R' 0 := stD_congr _ _ _ _ _ (fun o ho => hR _ (by omega))
  have e1 : stD q R (q + 2) = stD q R' (q + 2) := stD_congr _ _ _ _ _ (fun o ho => hR _ (by omega))
  have ew : ∀ j : Fin k, wrD g R (2 * (q + 2) + j.val * (g + 3)) = wrD g R' (2 * (q + 2) + j.val * (g + 3)) := by
    intro j; refine wrD_congr _ _ _ _ _ (fun o ho => hR _ ?_)
    have := jlt (g := g) j o ho; omega
  have es : symOf k q g R qz pltn plt inb = symOf k q g R' qz' pltn plt inb := by
    funext j
    have hw : wrD g R (2 * (q + 2) + k * (g + 3) + j.val * (g + 3)) =
        wrD g R' (2 * (q + 2) + k * (g + 3) + j.val * (g + 3)) := by
      refine wrD_congr _ _ _ _ _ (fun o ho => hR _ ?_)
      have := jlt (g := g) j o ho; omega
    simp only [symOf, hq j.val j.isLt, hR (aR k q g - 1) (by omega), hw]
  simp only [core, e0, e1, ew, es]

theorem getD_padTo (I A : List Bool) (l : ℕ) (hl : l < I.length) :
    (padTo I A).getD l false = A.getD l false := by
  simp only [padTo]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hl]
  by_cases h : l < A.length
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_append_right (by omega), List.getElem?_replicate,
      List.getElem?_eq_none (show A.length ≤ l by omega)]
    split <;> rfl

/-- read bit `l` of the second component. -/
theorem readE (l : ℕ) : ComputableInPolyTime EB Computability.encodeBool
    (fun p : List Bool × List Bool => p.2.getD l false) := by
  have h := comp sndB (TMC.Table.tableB_polyTime (l + 1) (fun z => z.getD l false))
  refine retype _ _ _ id (fun _ => rfl) (fun p => ?_) h
  simp only [id]
  rw [getD_padTo _ _ _ (by simp)]

/-- the first component. -/
theorem fstE : ComputableInPolyTime encodePair (fun y : List Bool => y) (fun p : List Bool × List Bool => p.1) := by
  have h := comp (TMC.Fan.swapT (fun y : List Bool => y) (fun y : List Bool => y)) (comp toEB sndB)
  exact h

/-- the finite Boolean part of `chk`, read off the bit vector. -/
def Gc (k q g : ℕ) (δ : Fin (q + 2) → (Fin k → Fin (g + 3)) → Fin (q + 2) × (Fin k → Fin (g + 3)))
    (l : List Bool) : Bool :=
  core k q g δ (fun m => (l.drop 1).getD m false) (l.getD 0 false)
    (((l.drop 1).drop (aR k q g)).getD 0 false) (((l.drop 1).drop (aR k q g)).getD 1 false)
    (fun j => (((l.drop 1).drop (aR k q g)).drop 2).getD j false)
    ((((l.drop 1).drop (aR k q g)).drop (2 + k)).getD 0 false)
    ((((l.drop 1).drop (aR k q g)).drop (2 + k)).getD 1 false)
    ((((l.drop 1).drop (aR k q g)).drop (2 + k)).getD 2 false)

theorem chkE (k q g c : ℕ) (δ : Fin (q + 2) → (Fin k → Fin (g + 3)) → Fin (q + 2) × (Fin k → Fin (g + 3)))
    (hP : ComputableInPolyTime TMC.Bridge.EU Nat.bits P)
    (hQ : ComputableInPolyTime TMC.Bridge.EU Nat.bits Q) :
    ComputableInPolyTime EB Computability.encodeBool (chkM k q g c δ P Q) := by
  set a := aR k q g with ha
  have pre : ComputableInPolyTime EB EB (fun p : List Bool × List Bool => (p.1, p.2.drop a)) :=
    TMC.Split.dropB a
  have TTE := TMC.Poly.stepsB c
  have gtE : ComputableInPolyTime EB Computability.encodeBool
      (fun p : List Bool × List Bool => decide (TT c p.1.length < nu (p.2.drop a))) := by
    have h := comp pre (ltN TTE tE); exact h
  have eqE : ComputableInPolyTime EB Computability.encodeBool
      (fun p : List Bool × List Bool => decide (nu (p.2.drop a) = TT c p.1.length)) := by
    have h := comp pre (eqN tE TTE); exact h
  have z0E : ComputableInPolyTime EB Computability.encodeBool
      (fun p : List Bool × List Bool => decide (nu (p.2.drop a) = 0)) := by
    have h := comp pre (eqN tE (cE 0)); exact h
  have qzE : ∀ j : ℕ, ComputableInPolyTime EB Computability.encodeBool
      (fun p : List Bool × List Bool => decide (Q (j, p.1.length, nu (p.2.drop a)) = 0)) := fun j => by
    have h := comp pre (eqN (headN hQ j) (cE 0)); exact h
  have pnE : ComputableInPolyTime EB Computability.encodeBool
      (fun p : List Bool × List Bool => decide (P (0, p.1.length, nu (p.2.drop a)) < p.1.length)) := by
    have h := comp pre (ltN (headN hP 0) nE); exact h
  have plE : ComputableInPolyTime EB Computability.encodeBool
      (fun p : List Bool × List Bool => decide (P (0, p.1.length, nu (p.2.drop a)) < p.1.length + 2 ^ p.1.length)) := by
    have h := comp pre (ltN (headN hP 0) (addN nE wE)); exact h
  have inE : ComputableInPolyTime EB Computability.encodeBool
      (fun p : List Bool × List Bool => p.1.getD (P (0, p.1.length, nu (p.2.drop a))) false) := by
    have hb : ComputableInPolyTime EB Nat.bits
        (fun p : List Bool × List Bool => P (0, p.1.length, nu (p.2.drop a))) := by
      have h := comp pre (comp (headN hP 0) TMC.Bridge.bitsOut_polyTime); exact h
    have hf := fanC TMC.Fst.fstB hb
    have hf' := retype EB (fun q : List Bool × ℕ => pairs q.1 ++ false :: Nat.bits q.2)
      (fun p : List Bool × List Bool => (p.1, P (0, p.1.length, nu (p.2.drop a)))) id (fun _ => rfl)
      (fun _ => by simp) hf
    have h := comp hf' TMC.Lookup.lookup_polyTime
    exact h
  set rds : List (List Bool × List Bool → Bool) := (List.range a).map (fun l => fun p => p.2.getD l false)
  set qzs : List (List Bool × List Bool → Bool) :=
    (List.range k).map (fun j => fun p => decide (Q (j, p.1.length, nu (p.2.drop a)) = 0))
  set fs := rds ++ ([fun p => decide (nu (p.2.drop a) = TT c p.1.length), fun p => decide (nu (p.2.drop a) = 0)] ++
    (qzs ++ [fun p => decide (P (0, p.1.length, nu (p.2.drop a)) < p.1.length),
      fun p => decide (P (0, p.1.length, nu (p.2.drop a)) < p.1.length + 2 ^ p.1.length),
      fun p => p.1.getD (P (0, p.1.length, nu (p.2.drop a))) false])) with hfs
  have hs : ∀ f ∈ fs, ComputableInPolyTime EB Computability.encodeBool f := by
    intro f hf
    simp only [hfs, rds, qzs, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hf
    rcases hf with ⟨l, -, rfl⟩ | (rfl | rfl) | ⟨j, -, rfl⟩ | rfl | rfl | rfl
    · exact readE l
    · exact eqE
    · exact z0E
    · exact qzE j
    · exact pnE
    · exact plE
    · exact inE
  have h := TMC.BoolKit.boolOf _ fs gtE hs (Gc k q g δ)
  refine retype _ _ _ id (fun _ => rfl) (fun p => ?_) h
  simp only [id]
  congr 1
  set Av := (List.range a).map (fun l => p.2.getD l false) with hAv
  set Cv := (List.range k).map (fun j => decide (Q (j, p.1.length, nu (p.2.drop a)) = 0)) with hCv
  set Dv := [decide (P (0, p.1.length, nu (p.2.drop a)) < p.1.length),
    decide (P (0, p.1.length, nu (p.2.drop a)) < p.1.length + 2 ^ p.1.length),
    p.1.getD (P (0, p.1.length, nu (p.2.drop a))) false] with hDv
  have hlist : ((fun p : List Bool × List Bool => decide (TT c p.1.length < nu (p.2.drop a))) :: fs).map (· p) =
      decide (TT c p.1.length < nu (p.2.drop a)) :: (Av ++ (decide (nu (p.2.drop a) = TT c p.1.length) ::
        decide (nu (p.2.drop a) = 0) :: (Cv ++ Dv))) := by
    simp [hfs, rds, qzs, hAv, hCv, hDv, List.map_append, Function.comp_def]
  rw [hlist]
  have hAl : Av.length = a := by simp [hAv]
  have hCl : Cv.length = k := by simp [hCv]
  simp only [Gc, List.drop_one, List.tail_cons, List.getD_cons_zero, ← ha]
  rw [List.drop_left' hAl]
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.drop_succ_cons, List.drop_zero]
  have hD : (decide (nu (p.2.drop a) = TT c p.1.length) :: decide (nu (p.2.drop a) = 0) :: (Cv ++ Dv)).drop (2 + k) = Dv := by
    rw [show 2 + k = k + 1 + 1 by omega]; simp only [List.drop_succ_cons]
    exact List.drop_left' hCl
  rw [hD]
  unfold chkM
  rw [← ha]
  apply core_congr
  · intro m hm
    rw [← ha] at hm
    rw [List.getD_append _ _ _ _ (by rw [hAl]; exact hm)]
    simp [hAv, List.getD_eq_getElem?_getD, List.getElem?_range hm]
  · intro j hj
    rw [List.getD_append _ _ _ _ (by rw [hCl]; exact hj)]
    simp [hCv, List.getD_eq_getElem?_getD, List.getElem?_range hj]

end TMC.SuccM

#print axioms TMC.SuccM.idxE
