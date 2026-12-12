import PEqualNP.TMC.Index

/-! # Building calculator stacks from an index `(x, i)`

* `fanC`: fan-out with concatenated outputs, `a ↦ eb (f a) ++ ec (g a)`; with `encodeNat` outputs this
  builds calculator stacks of any depth from separate machines.
* `pow2X_polyTime : (x, i) ↦ encodeNat (2 ^ |x|)` on `encodePair`.
-/

namespace TMC.Atoms
open TMC Prog TMC.Add TMC.ZipNat TMC.Conv TMC.Pad TMC.Bridge PEqualNP.CircuitLowerBounds
open PEqualNP.Library PEqualNP.Library.Machines

/-- **Fan-out, concatenated**: `a ↦ eb (f a) ++ ec (g a)`. -/
theorem fanC {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : α → γ} (hf : ComputableInPolyTime ea eb f) (hg : ComputableInPolyTime ea ec g) :
    ComputableInPolyTime ea (fun q : β × γ => eb q.1 ++ ec q.2) (fun a => (f a, g a)) :=
  TMC.Pipeline.comp (TMC.Fan.fan hf hg)
    (TMC.Pipeline.retype (fun q : β × γ => encodePair (eb q.1, ec q.2)) (fun q : β × γ => eb q.1 ++ ec q.2)
      (fun q => q) (fun q => (eb q.1, ec q.2)) (fun _ => rfl) (fun _ => rfl) cpt_append)

theorem bits_two_pow (n : ℕ) : Nat.bits (2 ^ n) = List.replicate n false ++ [true] := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 2 ^ (n + 1) = Nat.bit false (2 ^ n) := by simp [Nat.bit, pow_succ]; ring
    rw [h, Nat.bits_append_bit _ _ (by intro h0; exact absurd h0 (by positivity)), ih]
    simp [List.replicate_succ]

variable {n : ℕ}

def p2B (a b : Fin n) : BB n :=
  TMC.B.popA a (TMC.B.popA a (TMC.B.pushC b false (TMC.B.pushC b true (TMC.B.peekA a .done))))

theorem p2L_run (a b : Fin n) (hab : a ≠ b) (R : List Bool) : ∀ (D : List Bool) (S : BS n),
    S a = pairs D ++ false :: R →
    ∃ t, t ≤ 2 * D.length + 1 ∧
      Run (.whil (accSat id) (.blk (p2B a b)) : BP n) ((S a).head?, S)
        (some false, Function.update (Function.update S a (false :: R)) b
          (pairs (List.replicate D.length false) ++ S b)) t
  | [], S, h => ⟨1, le_refl _, by
      have h' : S a = false :: R := by simpa [pairs] using h
      refine Run.reto (Run.whil_f (by simp [h', accSat])) ?_
      rw [h']
      simp only [List.head?_cons, List.length_nil, List.replicate_zero, pairs, List.flatMap_nil, List.nil_append]
      rw [upd_self_of S a _ h', Function.update_eq_self]⟩
  | x :: D, S, h => by
      have h' : S a = true :: x :: (pairs D ++ false :: R) := by simpa [pairs] using h
      let S' := Function.update (Function.update S a (pairs D ++ false :: R)) b (true :: false :: S b)
      obtain ⟨t', ht', hr⟩ := p2L_run a b hab R D S' (by simp [S', Function.update_apply, hab])
      refine ⟨1 + t' + 1, by simp; omega, ?_⟩
      have hb : Blk.run (p2B a b) ((S a).head?, S) = ((S' a).head?, S') := by
        simp only [p2B, TMC.B.popA, TMC.B.pushC, TMC.B.peekA, Blk.run, h']
        congr 1
        · simp [S', Function.update_apply, hab]
        · funext k; simp only [S', Function.update_apply]; split_ifs <;> simp_all
      have e : Function.update (Function.update S' a (false :: R)) b
            (pairs (List.replicate D.length false) ++ S' b) =
          Function.update (Function.update S a (false :: R)) b
            (pairs (List.replicate (x :: D).length false) ++ S b) := by
        funext k; simp only [S', Function.update_apply]
        split_ifs <;> simp_all [List.replicate_succ', pairs]
      rw [← e]
      exact Run.whil_t (by simp [h', accSat]) (hb ▸ Run.blk _ _) hr

def pow2P : BP 6 :=
  .seq (.blk (TMC.B.pushC 1 false (TMC.B.pushC 1 true (TMC.B.pushC 1 true (TMC.B.peekA 0 .done)))))
  (.seq (.whil (accSat id) (.blk (p2B 0 1))) (.seq (.blk (TMC.B.popA 0 .done)) (moveTo 0 [])))

theorem pow2P_run (X I : List Bool) : ∃ t, t ≤ 2 * X.length + 2 * I.length + 6 ∧
    Run pow2P (none, mk (pairs X ++ false :: I) [] [] [] [] [])
      (none, mk [] (encodeNat (2 ^ X.length)) [] [] [] []) t := by
  have h1 := Run.blk (TMC.B.pushC 1 false (TMC.B.pushC 1 true (TMC.B.pushC 1 true (TMC.B.peekA 0 .done))) : BB 6)
    (none, mk (pairs X ++ false :: I) [] [] [] [] [])
  have e1 : Blk.run (TMC.B.pushC 1 false (TMC.B.pushC 1 true (TMC.B.pushC 1 true (TMC.B.peekA 0 .done))) : BB 6)
      (none, mk (pairs X ++ false :: I) [] [] [] [] []) =
      ((mk (pairs X ++ false :: I) [true, true, false] [] [] [] [] 0).head?,
        mk (pairs X ++ false :: I) [true, true, false] [] [] [] []) := by
    simp only [TMC.B.pushC, TMC.B.peekA, Blk.run]
    refine Prod.ext (by simp [mk, Function.update_apply]) ?_
    funext k; fin_cases k <;> simp [mk, Function.update_apply]
  rw [e1] at h1
  obtain ⟨t2, ht2, h2⟩ := p2L_run (0 : Fin 6) 1 (by decide) I X
    (mk (pairs X ++ false :: I) [true, true, false] [] [] [] []) (by simp [mk])
  have e2 : Function.update (Function.update (mk (pairs X ++ false :: I) [true, true, false] [] [] [] []) 0
      (false :: I)) 1 (pairs (List.replicate X.length false) ++ mk (pairs X ++ false :: I) [true, true, false] [] [] [] [] 1) =
      mk (false :: I) (encodeNat (2 ^ X.length)) [] [] [] [] := by
    funext k; fin_cases k <;> simp [mk, Function.update_apply, encodeNat, bits_two_pow, pairs]
  rw [e2] at h2
  have h3 := Run.blk (TMC.B.popA 0 .done : BB 6) (some false, mk (false :: I) (encodeNat (2 ^ X.length)) [] [] [] [])
  have e3 : Blk.run (TMC.B.popA 0 .done : BB 6) (some false, mk (false :: I) (encodeNat (2 ^ X.length)) [] [] [] []) =
      (some false, mk I (encodeNat (2 ^ X.length)) [] [] [] []) := by
    simp only [TMC.B.popA, Blk.run]
    refine Prod.ext (by simp [mk]) ?_
    funext k; fin_cases k <;> simp [mk, Function.update_apply]
  rw [e3] at h3
  have h4 := moveTo_run (0 : Fin 6) [] (by simp) (by simp) (some false) (mk I (encodeNat (2 ^ X.length)) [] [] [] [])
  have e4 : moveToS (0 : Fin 6) [] (mk I (encodeNat (2 ^ X.length)) [] [] [] []) =
      mk [] (encodeNat (2 ^ X.length)) [] [] [] [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e4] at h4
  refine ⟨_, ?_, Run.seq h1 (Run.seq h2 (Run.seq h3 h4))⟩
  simp [mk]; omega

theorem pow2B_polyTime : ComputableInPolyTime
    (fun p : List Bool × List Bool => pairs p.1 ++ false :: p.2) encodeNat (fun p => 2 ^ p.1.length) := by
  refine computableInPolyTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ pow2P 0 1 none
    (Equiv.refl _) (Equiv.refl _) (Polynomial.C 2 * Polynomial.X + Polynomial.C 7) (fun p => ?_)
  obtain ⟨t, ht, hr⟩ := pow2P_run p.1 p.2
  simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1]
  refine ⟨t, ?_, hr⟩
  have : (pairs p.1).length = 2 * p.1.length := length_pairs _
  simp; omega

/-- **`2 ^ |x|`** on `encodePair (x, i)`. -/
theorem pow2X_polyTime : ComputableInPolyTime encodePair encodeNat
    (fun p : List Bool × List Bool => 2 ^ p.1.length) := by
  have h := TMC.Pipeline.comp
    (TMC.Pipeline.retype encodePair (fun p : List Bool × List Bool => pairs p.1 ++ false :: p.2)
      (fun p => p) id (fun _ => rfl) (fun _ => rfl) pairIn_polyTime) pow2B_polyTime
  exact h

/-- The Bool form of an index pair (`fan` needs Bool encodings). -/
abbrev EB : List Bool × List Bool → List Bool := fun p => pairs p.1 ++ false :: p.2

theorem toEB : ComputableInPolyTime encodePair EB (fun p => p) :=
  TMC.Pipeline.retype encodePair EB (fun p => p) id (fun _ => rfl) (fun _ => rfl) pairIn_polyTime

theorem sndB : ComputableInPolyTime EB (fun r : List Bool => r) (fun p => p.2) := by
  refine computableInPolyTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ TMC.Stack.dropP 0 1 none
    (Equiv.refl _) (Equiv.refl _) (Polynomial.C 10 * Polynomial.X + Polynomial.C 20) (fun p => ?_)
  have h1 := movePairs_run (0 : Fin 6) [] (by simp) (by simp) p.1 p.2 none
    (mk (pairs p.1 ++ false :: p.2) [] [] [] [] []) (by simp [mk])
  have e1 : (fun k => if k = (0 : Fin 6) then p.2 else if k ∈ ([] : List (Fin 6)) then
      pairs p.1.reverse ++ mk (pairs p.1 ++ false :: p.2) [] [] [] [] [] k
      else mk (pairs p.1 ++ false :: p.2) [] [] [] [] [] k) = mk p.2 [] [] [] [] [] := by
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
  refine ⟨_, ?_, Run.seq h1 (Run.seq h2 h3)⟩
  have : (pairs p.1).length = 2 * p.1.length := length_pairs _
  simp [mk]
  omega

/-- A head position as a number: `(x, i) ↦ encodeNat (P (j, |x|, ν i))`, on the Bool form. -/
theorem headN {P : ℕ × ℕ × ℕ → ℕ} (hP : ComputableInPolyTime TMC.Bridge.EU Nat.bits P) (j : ℕ) :
    ComputableInPolyTime EB encodeNat (fun p : List Bool × List Bool => P (j, p.1.length, nu p.2)) := by
  have h := TMC.Pipeline.comp (TMC.Pipeline.comp (TMC.Index.euB_polyTime j) hP) bitsIn_polyTime
  exact h

/-- **Final step of every `idx`**: from an address machine on the Bool form, the `encodePair`
machine `(x, i) ↦ padTo i (Nat.bits (addr (x, i)))`. -/
theorem idxOf {addr : List Bool × List Bool → ℕ} (h : ComputableInPolyTime EB encodeNat addr) :
    ComputableInPolyTime encodePair (fun y : List Bool => y)
      (fun p : List Bool × List Bool => padTo p.2 (Nat.bits (addr p))) := by
  have hb := TMC.Pipeline.comp h bitsOut_polyTime
  have hp := TMC.Fan.fan hb sndB
  have hpad := TMC.Pipeline.retype (fun q : ℕ × List Bool => encodePair (Nat.bits q.1, q.2)) (fun y : List Bool => y)
    (fun q : ℕ × List Bool => padTo q.2 (Nat.bits q.1)) (fun q => (Nat.bits q.1, q.2)) (fun _ => rfl) (fun _ => rfl)
    TMC.Pad.pad_polyTime
  have h2 := TMC.Pipeline.comp toEB (TMC.Pipeline.comp hp hpad)
  exact h2

/-- **Example `idx`**: `(x, i) ↦ padTo i (Nat.bits (2 ^ |x| + P (0, |x|, ν i)))`, the witness-region
address of the succinct-tableau plan, for any head-position machine `P`. -/
theorem idxDemo {P : ℕ × ℕ × ℕ → ℕ} (hP : ComputableInPolyTime TMC.Bridge.EU Nat.bits P) :
    ComputableInPolyTime encodePair (fun y : List Bool => y)
      (fun p : List Bool × List Bool => padTo p.2 (Nat.bits (2 ^ p.1.length + P (0, p.1.length, nu p.2)))) := by
  refine idxOf ?_
  have hs := fanC pow2B_polyTime (headN hP 0)
  have ha := TMC.Pipeline.retype (fun q : ℕ × ℕ => encodeNat q.1 ++ encodeNat q.2) encodeNat
    (fun q : ℕ × ℕ => q.1 + q.2) (fun q => (q.1, q.2, [])) (fun _ => by simp) (fun _ => by simp)
    TMC.Calc.addR_polyTime
  have h := TMC.Pipeline.comp hs ha
  exact h

end TMC.Atoms

#print axioms TMC.Atoms.fanC
#print axioms TMC.Atoms.pow2X_polyTime
#print axioms TMC.Atoms.idxDemo
