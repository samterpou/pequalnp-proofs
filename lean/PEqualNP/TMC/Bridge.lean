import PEqualNP.TMC.Conv
import PEqualNP.TMC.Pipeline
import PEqualNP.TMC.Mul
import PEqualNP.Library.Machines.Pairing

/-! # Bridges between the hub's encodings and the calculator

* `bitsOut_polyTime : ComputableInPolyTime encodeNat Nat.bits id`
* `bitsIn_polyTime  : ComputableInPolyTime Nat.bits encodeNat id`
* `eIn_polyTime`    : `true^a false true^b false (Nat.bits c)` ↦ `encodeNat a ++ encodeNat b ++ encodeNat c`
* `ofCalc`          : any calculator program for `f (a, b, c)` gives
                      `ComputableInPolyTime E Nat.bits f` for that input format `E`.
-/

namespace TMC.Bridge
open TMC Prog TMC.Add TMC.ZipNat TMC.Conv PEqualNP.CircuitLowerBounds

/-! ### encodeNat → raw bits -/

def outP : BP 6 :=
  .seq (.blk (TMC.B.peekA 0 .done)) (.seq (.whil (accSat id) (.blk (outB 0 2)))
    (.seq (.blk (TMC.B.popA 0 .done)) (moveTo 2 [1])))

theorem outP_run (A : List Bool) : ∃ t, t ≤ 4 * A.length + 6 ∧
    Run outP (none, mk (pairs A ++ [false]) [] [] [] [] []) (none, mk [] A [] [] [] []) t := by
  have h1 := Run.blk (TMC.B.peekA 0 .done : BB 6) (none, mk (pairs A ++ [false]) [] [] [] [] [])
  have e1 : Blk.run (TMC.B.peekA 0 .done : BB 6) (none, mk (pairs A ++ [false]) [] [] [] [] []) =
      ((mk (pairs A ++ [false]) [] [] [] [] [] 0).head?, mk (pairs A ++ [false]) [] [] [] [] []) := by
    simp [TMC.B.peekA, Blk.run]
  rw [e1] at h1
  obtain ⟨t2, ht2, h2⟩ := outL_run (0 : Fin 6) 2 (by decide) [] A (mk (pairs A ++ [false]) [] [] [] [] []) (by simp [mk])
  have e2 : Function.update (Function.update (mk (pairs A ++ [false]) [] [] [] [] []) 0 [false]) 2
      (A.reverse ++ mk (pairs A ++ [false]) [] [] [] [] [] 2) = mk [false] [] A.reverse [] [] [] := by
    funext k; fin_cases k <;> simp [mk, Function.update_apply]
  rw [e2] at h2
  have h3 := Run.blk (TMC.B.popA 0 .done : BB 6) (some false, mk [false] [] A.reverse [] [] [])
  have e3 : Blk.run (TMC.B.popA 0 .done : BB 6) (some false, mk [false] [] A.reverse [] [] []) =
      (some false, mk [] [] A.reverse [] [] []) := by
    simp only [TMC.B.popA, Blk.run]
    refine Prod.ext (by simp [mk]) ?_
    funext k; fin_cases k <;> simp [mk, Function.update_apply]
  rw [e3] at h3
  have h4 := moveTo_run (2 : Fin 6) [1] (by simp) (by simp) (some false) (mk [] [] A.reverse [] [] [])
  have e4 : moveToS (2 : Fin 6) [1] (mk [] [] A.reverse [] [] []) = mk [] A [] [] [] [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e4] at h4
  refine ⟨_, ?_, Run.seq h1 (Run.seq h2 (Run.seq h3 h4))⟩
  simp [mk]; omega

theorem bitsOut_polyTime : PEqualNP.Library.ComputableInPolyTime encodeNat Nat.bits (fun m => m) := by
  refine computableInPolyTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ outP 0 1 none
    (Equiv.refl _) (Equiv.refl _) (Polynomial.C 4 * Polynomial.X + Polynomial.C 7) (fun m => ?_)
  obtain ⟨t, ht, hr⟩ := outP_run (Nat.bits m)
  simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1]
  refine ⟨t, ?_, by simpa [encodeNat, pairs] using hr⟩
  simp [encodeNat]
  have h1 : (pairs (Nat.bits m)).length = 2 * (Nat.bits m).length := length_pairs _
  simp [pairs] at h1
  omega

/-! ### raw bits → encodeNat -/

def inP : BP 6 :=
  .seq (.blk (TMC.B.pushC 1 false (TMC.B.peekA 0 .done))) (.seq (.whil full (.blk (inB 0 2))) (moveTo 2 [1]))

theorem inP_run (A : List Bool) : ∃ t, t ≤ 6 * A.length + 4 ∧
    Run inP (none, mk A [] [] [] [] []) (none, mk [] (pairs A ++ [false]) [] [] [] []) t := by
  have h1 := Run.blk (TMC.B.pushC 1 false (TMC.B.peekA 0 .done) : BB 6) (none, mk A [] [] [] [] [])
  have e1 : Blk.run (TMC.B.pushC 1 false (TMC.B.peekA 0 .done) : BB 6) (none, mk A [] [] [] [] []) =
      ((mk A [false] [] [] [] [] 0).head?, mk A [false] [] [] [] []) := by
    simp only [TMC.B.pushC, TMC.B.peekA, Blk.run]
    refine Prod.ext (by simp [mk]) ?_
    funext k; fin_cases k <;> simp [mk, Function.update_apply]
  rw [e1] at h1
  obtain ⟨t2, ht2, h2⟩ := inL_run (0 : Fin 6) 2 (by decide) A (mk A [false] [] [] [] []) (by simp [mk])
  have e2 : Function.update (Function.update (mk A [false] [] [] [] []) 0 []) 2
      ((pairs A).reverse ++ mk A [false] [] [] [] [] 2) = mk [] [false] (pairs A).reverse [] [] [] := by
    funext k; fin_cases k <;> simp [mk, Function.update_apply]
  rw [e2] at h2
  have h3 := moveTo_run (2 : Fin 6) [1] (by simp) (by simp) none (mk [] [false] (pairs A).reverse [] [] [])
  have e3 : moveToS (2 : Fin 6) [1] (mk [] [false] (pairs A).reverse [] [] []) = mk [] (pairs A ++ [false]) [] [] [] [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e3] at h3
  refine ⟨_, ?_, Run.seq h1 (Run.seq h2 h3)⟩
  have : (pairs A).length = 2 * A.length := length_pairs _
  simp [mk]; omega

theorem bitsIn_polyTime : PEqualNP.Library.ComputableInPolyTime Nat.bits encodeNat (fun m => m) := by
  refine computableInPolyTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ inP 0 1 none
    (Equiv.refl _) (Equiv.refl _) (Polynomial.C 6 * Polynomial.X + Polynomial.C 5) (fun m => ?_)
  obtain ⟨t, ht, hr⟩ := inP_run (Nat.bits m)
  simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1]
  refine ⟨t, ?_, by simpa [encodeNat, pairs] using hr⟩
  simp; omega

/-! ### the unary-unary-bits input format -/

/-- The input format `true^a false true^b false (Nat.bits c)`. -/
abbrev EU : ℕ × ℕ × ℕ → List Bool := fun p =>
  List.replicate p.1 true ++ false :: List.replicate p.2.1 true ++ false :: Nat.bits p.2.2

abbrev E3c : ℕ × ℕ × ℕ → List Bool := fun p => encodeNat p.1 ++ encodeNat p.2.1 ++ encodeNat p.2.2

def eP : BP 6 :=
  .seq (.blk (TMC.B.peekA 0 .done)) (.seq (cntL 0 2 5)
  (.seq (.blk (TMC.B.popA 0 (TMC.B.peekA 0 .done))) (.seq (cntL 0 3 5)
  (.seq (.blk (TMC.B.popA 0 (TMC.B.pushC 1 false (TMC.B.peekA 0 .done)))) (.seq (.whil full (.blk (inB 0 4)))
  (.seq (moveTo 4 [1])
  (.seq (.blk (TMC.B.pushC 1 false (TMC.B.peekA 3 .done))) (.seq (.whil full (.blk (inB 3 4)))
  (.seq (moveTo 4 [1])
  (.seq (.blk (TMC.B.pushC 1 false (TMC.B.peekA 2 .done))) (.seq (.whil full (.blk (inB 2 4)))
  (moveTo 4 [1]))))))))))))

theorem eP_run (a b : ℕ) (C : List Bool) : ∃ t,
    t ≤ a * (4 * a + 9) + b * (4 * b + 9) + 6 * a + 6 * b + 6 * C.length + 20 ∧
    Run eP (none, mk (List.replicate a true ++ false :: (List.replicate b true ++ false :: C)) [] [] [] [] [])
      (none, mk [] (pairs (Nat.bits a) ++ false :: (pairs (Nat.bits b) ++ false :: (pairs C ++ [false])))
        [] [] [] []) t := by
  set A := Nat.bits a with hA
  set B := Nat.bits b with hB
  set R := List.replicate b true ++ false :: C with hR
  -- 1
  have h1 := Run.blk (TMC.B.peekA 0 .done : BB 6) (none, mk (List.replicate a true ++ false :: R) [] [] [] [] [])
  have e1 : Blk.run (TMC.B.peekA 0 .done : BB 6) (none, mk (List.replicate a true ++ false :: R) [] [] [] [] []) =
      ((mk (List.replicate a true ++ false :: R) [] [] [] [] [] 0).head?,
        mk (List.replicate a true ++ false :: R) [] [] [] [] []) := by
    simp [TMC.B.peekA, Blk.run]
  rw [e1] at h1
  -- 2
  obtain ⟨t2, ht2, h2⟩ := cntL_run (0 : Fin 6) 2 5 (by decide) (by decide) (by decide) R a 0
    (mk (List.replicate a true ++ false :: R) [] [] [] [] []) (by simp [mk]) (by simp [mk]) (by simp [mk])
  have e2 : Function.update (Function.update (mk (List.replicate a true ++ false :: R) [] [] [] [] []) 0
      (false :: R)) 2 (Nat.bits (0 + a)) = mk (false :: R) [] A [] [] [] := by
    funext k; fin_cases k <;> simp [mk, Function.update_apply, hA]
  rw [e2] at h2
  -- 3
  have h3 := Run.blk (TMC.B.popA 0 (TMC.B.peekA 0 .done) : BB 6) (some false, mk (false :: R) [] A [] [] [])
  have e3 : Blk.run (TMC.B.popA 0 (TMC.B.peekA 0 .done) : BB 6) (some false, mk (false :: R) [] A [] [] []) =
      ((mk R [] A [] [] [] 0).head?, mk R [] A [] [] []) := by
    simp only [TMC.B.popA, TMC.B.peekA, Blk.run]
    refine Prod.ext (by simp [mk, Function.update_apply]) ?_
    funext k; fin_cases k <;> simp [mk, Function.update_apply]
  rw [e3] at h3
  -- 4
  obtain ⟨t4, ht4, h4⟩ := cntL_run (0 : Fin 6) 3 5 (by decide) (by decide) (by decide) C b 0
    (mk R [] A [] [] []) (by simp [mk, hR]) (by simp [mk]) (by simp [mk])
  have e4 : Function.update (Function.update (mk R [] A [] [] []) 0 (false :: C)) 3 (Nat.bits (0 + b)) =
      mk (false :: C) [] A B [] [] := by
    funext k; fin_cases k <;> simp [mk, Function.update_apply, hB]
  rw [e4] at h4
  -- 5
  have h5 := Run.blk (TMC.B.popA 0 (TMC.B.pushC 1 false (TMC.B.peekA 0 .done)) : BB 6)
    (some false, mk (false :: C) [] A B [] [])
  have e5 : Blk.run (TMC.B.popA 0 (TMC.B.pushC 1 false (TMC.B.peekA 0 .done)) : BB 6)
      (some false, mk (false :: C) [] A B [] []) = ((mk C [false] A B [] [] 0).head?, mk C [false] A B [] []) := by
    simp only [TMC.B.popA, TMC.B.pushC, TMC.B.peekA, Blk.run]
    refine Prod.ext (by simp [mk, Function.update_apply]) ?_
    funext k; fin_cases k <;> simp [mk, Function.update_apply]
  rw [e5] at h5
  -- 6, 7
  obtain ⟨t6, ht6, h6⟩ := inL_run (0 : Fin 6) 4 (by decide) C (mk C [false] A B [] []) (by simp [mk])
  have e6 : Function.update (Function.update (mk C [false] A B [] []) 0 []) 4
      ((pairs C).reverse ++ mk C [false] A B [] [] 4) = mk [] [false] A B (pairs C).reverse [] := by
    funext k; fin_cases k <;> simp [mk, Function.update_apply]
  rw [e6] at h6
  have h7 := moveTo_run (4 : Fin 6) [1] (by simp) (by simp) none (mk [] [false] A B (pairs C).reverse [])
  have e7 : moveToS (4 : Fin 6) [1] (mk [] [false] A B (pairs C).reverse []) = mk [] (pairs C ++ [false]) A B [] [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e7] at h7
  -- 8, 9, 10
  have h8 := Run.blk (TMC.B.pushC 1 false (TMC.B.peekA 3 .done) : BB 6) (none, mk [] (pairs C ++ [false]) A B [] [])
  have e8 : Blk.run (TMC.B.pushC 1 false (TMC.B.peekA 3 .done) : BB 6) (none, mk [] (pairs C ++ [false]) A B [] []) =
      ((mk [] (false :: (pairs C ++ [false])) A B [] [] 3).head?, mk [] (false :: (pairs C ++ [false])) A B [] []) := by
    simp only [TMC.B.pushC, TMC.B.peekA, Blk.run]
    refine Prod.ext (by simp [mk, Function.update_apply]) ?_
    funext k; fin_cases k <;> simp [mk, Function.update_apply]
  rw [e8] at h8
  obtain ⟨t9, ht9, h9⟩ := inL_run (3 : Fin 6) 4 (by decide) B (mk [] (false :: (pairs C ++ [false])) A B [] []) (by simp [mk])
  have e9 : Function.update (Function.update (mk [] (false :: (pairs C ++ [false])) A B [] []) 3 []) 4
      ((pairs B).reverse ++ mk [] (false :: (pairs C ++ [false])) A B [] [] 4) =
      mk [] (false :: (pairs C ++ [false])) A [] (pairs B).reverse [] := by
    funext k; fin_cases k <;> simp [mk, Function.update_apply]
  rw [e9] at h9
  have h10 := moveTo_run (4 : Fin 6) [1] (by simp) (by simp) none (mk [] (false :: (pairs C ++ [false])) A [] (pairs B).reverse [])
  have e10 : moveToS (4 : Fin 6) [1] (mk [] (false :: (pairs C ++ [false])) A [] (pairs B).reverse []) =
      mk [] (pairs B ++ false :: (pairs C ++ [false])) A [] [] [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e10] at h10
  -- 11, 12, 13
  have h11 := Run.blk (TMC.B.pushC 1 false (TMC.B.peekA 2 .done) : BB 6) (none, mk [] (pairs B ++ false :: (pairs C ++ [false])) A [] [] [])
  have e11 : Blk.run (TMC.B.pushC 1 false (TMC.B.peekA 2 .done) : BB 6) (none, mk [] (pairs B ++ false :: (pairs C ++ [false])) A [] [] []) =
      ((mk [] (false :: (pairs B ++ false :: (pairs C ++ [false]))) A [] [] [] 2).head?,
        mk [] (false :: (pairs B ++ false :: (pairs C ++ [false]))) A [] [] []) := by
    simp only [TMC.B.pushC, TMC.B.peekA, Blk.run]
    refine Prod.ext (by simp [mk, Function.update_apply]) ?_
    funext k; fin_cases k <;> simp [mk, Function.update_apply]
  rw [e11] at h11
  obtain ⟨t12, ht12, h12⟩ := inL_run (2 : Fin 6) 4 (by decide) A (mk [] (false :: (pairs B ++ false :: (pairs C ++ [false]))) A [] [] []) (by simp [mk])
  have e12 : Function.update (Function.update (mk [] (false :: (pairs B ++ false :: (pairs C ++ [false]))) A [] [] []) 2 []) 4
      ((pairs A).reverse ++ mk [] (false :: (pairs B ++ false :: (pairs C ++ [false]))) A [] [] [] 4) =
      mk [] (false :: (pairs B ++ false :: (pairs C ++ [false]))) [] [] (pairs A).reverse [] := by
    funext k; fin_cases k <;> simp [mk, Function.update_apply]
  rw [e12] at h12
  have h13 := moveTo_run (4 : Fin 6) [1] (by simp) (by simp) none (mk [] (false :: (pairs B ++ false :: (pairs C ++ [false]))) [] [] (pairs A).reverse [])
  have e13 : moveToS (4 : Fin 6) [1] (mk [] (false :: (pairs B ++ false :: (pairs C ++ [false]))) [] [] (pairs A).reverse []) =
      mk [] (pairs A ++ false :: (pairs B ++ false :: (pairs C ++ [false]))) [] [] [] [] := by
    funext k; fin_cases k <;> simp [moveToS, mk]
  rw [e13] at h13
  refine ⟨_, ?_, Run.seq h1 (Run.seq h2 (Run.seq h3 (Run.seq h4 (Run.seq h5 (Run.seq h6 (Run.seq h7
    (Run.seq h8 (Run.seq h9 (Run.seq h10 (Run.seq h11 (Run.seq h12 h13)))))))))))⟩
  have la := length_bits_le a
  have lb := length_bits_le b
  have pa : (pairs A).length = 2 * A.length := length_pairs _
  have pb : (pairs B).length = 2 * B.length := length_pairs _
  have pc : (pairs C).length = 2 * C.length := length_pairs _
  simp only [Nat.zero_add] at ht2 ht4
  simp [mk] at ht6 ht9 ht12 ⊢
  rw [← hA] at la; rw [← hB] at lb
  omega

theorem eIn_polyTime : PEqualNP.Library.ComputableInPolyTime EU E3c (fun p => p) := by
  refine computableInPolyTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ eP 0 1 none
    (Equiv.refl _) (Equiv.refl _) (Polynomial.C 10 * Polynomial.X ^ 2 + Polynomial.C 20 * Polynomial.X + Polynomial.C 30)
    (fun p => ?_)
  obtain ⟨t, ht, hr⟩ := eP_run p.1 p.2.1 (Nat.bits p.2.2)
  simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1]
  refine ⟨t, ?_, by simpa [encodeNat, pairs] using hr⟩
  simp
  nlinarith

/-! ### the bridge -/

/-- **Bridge**: a calculator program computing `f (a, b, c)` on top of the stack gives a
polynomial-time machine from `true^a false true^b false (Nat.bits c)` to `Nat.bits (f (a, b, c))`. -/
theorem ofCalc {f : ℕ × ℕ × ℕ → ℕ}
    (h : PEqualNP.Library.ComputableInPolyTime TMC.Pipeline.E4 TMC.Pipeline.E2
      (fun p => (f (p.1, p.2.1, p.2.2.1), p.2.2.2))) :
    PEqualNP.Library.ComputableInPolyTime EU Nat.bits f := by
  have h' : PEqualNP.Library.ComputableInPolyTime E3c encodeNat f :=
    TMC.Pipeline.retype E3c encodeNat f (fun p => (p.1, p.2.1, p.2.2, []))
      (fun p => by simp [E3c]) (fun p => by simp) h
  have h2 := TMC.Pipeline.comp (TMC.Pipeline.comp eIn_polyTime h') bitsOut_polyTime
  exact h2

/-- Example: `(n, j, t) ↦ n * t + j` in the oblivious-tableau input format. -/
theorem demoE : PEqualNP.Library.ComputableInPolyTime EU Nat.bits (fun p => p.1 * p.2.2 + p.2.1) := by
  refine ofCalc ?_
  -- stack (n, j, t, r): rot → (j, t, n, r); rot → (t, n, j, r); mul → (t*n, j, r); add
  have h := TMC.Pipeline.comp (TMC.Pipeline.comp (TMC.Pipeline.comp TMC.Stack.rotR_polyTime TMC.Stack.rotR_polyTime)
    TMC.Pipeline.mul4) TMC.Calc.addR_polyTime
  refine TMC.Pipeline.retype _ _ _ id (fun _ => rfl) (fun p => ?_) h
  simp [Nat.mul_comm]

/-! ### `encodePair` inputs -/

/-- Any bit list `x ↦ pairs x ++ [false]` (self-delimiting form). -/
theorem rawIn_polyTime : PEqualNP.Library.ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)
    (fun x => pairs x ++ [false]) := by
  refine computableInPolyTime (Γ := fun _ : Fin 6 => Bool) (σ := Option Bool) _ _ _ inP 0 1 none
    (Equiv.refl _) (Equiv.refl _) (Polynomial.C 6 * Polynomial.X + Polynomial.C 5) (fun x => ?_)
  obtain ⟨t, ht, hr⟩ := inP_run x
  simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, initS_mk, initS_mk1]
  exact ⟨t, by simp; omega, hr⟩

/-- **encodePair to Bool**: `(x, y) ↦ pairs x ++ false :: y`, after which every TMC machine applies. -/
theorem pairIn_polyTime : PEqualNP.Library.ComputableInPolyTime PEqualNP.Library.encodePair
    (fun x : List Bool => x) (fun p : List Bool × List Bool => pairs p.1 ++ false :: p.2) := by
  have h := PEqualNP.Library.Machines.cpt_comp (PEqualNP.Library.Machines.cpt_first rawIn_polyTime)
    PEqualNP.Library.Machines.cpt_append
  refine TMC.Pipeline.retype _ _ _ id (fun _ => rfl) (fun p => ?_) h
  simp

end TMC.Bridge

#print axioms TMC.Bridge.bitsOut_polyTime
#print axioms TMC.Bridge.bitsIn_polyTime
#print axioms TMC.Bridge.eIn_polyTime
#print axioms TMC.Bridge.ofCalc
#print axioms TMC.Bridge.demoE
#print axioms TMC.Bridge.pairIn_polyTime
