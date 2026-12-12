import PEqualNP.TMC.Stack
import PEqualNP.TMC.NatOps

/-! # Encoding converters: raw `Nat.bits`, unary, and `encodeNat`

Generic loops (any number of stacks):
* `inL`  : raw bits `D` on `a`  ↦ `(pairs D).reverse` pushed on `b`
* `outL` : `pairs D ++ false :: R` on `a` ↦ `D.reverse` pushed on `b`
* `incP` : in-place binary increment of raw little-endian bits on `X` (scratch `T`)
* `cntL` : count a unary block `true^a false` on `U` into the counter on `X`
-/

namespace TMC.Conv
open TMC Prog TMC.Add TMC.ZipNat PEqualNP.CircuitLowerBounds

variable {n : ℕ}

theorem upd_self_of (S : BS n) (a : Fin n) (x : List Bool) (h : S a = x) : Function.update S a x = S := by
  rw [← h, Function.update_eq_self]

/-! ### raw bits → reversed pairs -/

def inB (a b : Fin n) : BB n := TMC.B.popA a (TMC.B.pushC b true (TMC.B.pushA b (TMC.B.peekA a .done)))

theorem inL_run (a b : Fin n) (hab : a ≠ b) : ∀ (D : List Bool) (S : BS n), S a = D →
    ∃ t, t ≤ 2 * D.length + 1 ∧
      Run (.whil full (.blk (inB a b)) : BP n) ((S a).head?, S)
        (none, Function.update (Function.update S a []) b ((pairs D).reverse ++ S b)) t
  | [], S, h => ⟨1, le_refl _, by
      refine Run.reto (Run.whil_f (by simp [h, full])) ?_
      rw [h]
      simp only [List.head?_nil, pairs, List.flatMap_nil, List.reverse_nil, List.nil_append]
      rw [upd_self_of S a [] h, Function.update_eq_self]⟩
  | x :: D, S, h => by
      let S' := Function.update (Function.update S a D) b (x :: true :: S b)
      obtain ⟨t', ht', hr⟩ := inL_run a b hab D S' (by simp [S', Function.update_apply, hab])
      refine ⟨1 + t' + 1, by simp; omega, ?_⟩
      have hb : Blk.run (inB a b) ((S a).head?, S) = ((S' a).head?, S') := by
        simp only [inB, TMC.B.popA, TMC.B.pushC, TMC.B.pushA, TMC.B.peekA, Blk.run, h]
        congr 1
        · simp [S', Function.update_apply, hab]
        · funext k; simp only [S', Function.update_apply]; split_ifs <;> simp_all
      have e : Function.update (Function.update S' a []) b ((pairs D).reverse ++ S' b) =
          Function.update (Function.update S a []) b ((pairs (x :: D)).reverse ++ S b) := by
        funext k; simp only [S', Function.update_apply]; split_ifs <;> simp_all [pairs]
      rw [← e]
      exact Run.whil_t (by simp [h, full]) (hb ▸ Run.blk _ _) hr

/-! ### pairs → reversed raw bits -/

def outB (a b : Fin n) : BB n := TMC.B.popA a (TMC.B.popA a (TMC.B.pushA b (TMC.B.peekA a .done)))

theorem outL_run (a b : Fin n) (hab : a ≠ b) (R : List Bool) : ∀ (D : List Bool) (S : BS n),
    S a = pairs D ++ false :: R →
    ∃ t, t ≤ 2 * D.length + 1 ∧
      Run (.whil (accSat id) (.blk (outB a b)) : BP n) ((S a).head?, S)
        (some false, Function.update (Function.update S a (false :: R)) b (D.reverse ++ S b)) t
  | [], S, h => ⟨1, le_refl _, by
      have h' : S a = false :: R := by simpa [pairs] using h
      refine Run.reto (Run.whil_f (by simp [h', accSat])) ?_
      rw [h']
      simp only [List.head?_cons, List.reverse_nil, List.nil_append]
      rw [upd_self_of S a _ h', Function.update_eq_self]⟩
  | x :: D, S, h => by
      have h' : S a = true :: x :: (pairs D ++ false :: R) := by simpa [pairs] using h
      let S' := Function.update (Function.update S a (pairs D ++ false :: R)) b (x :: S b)
      obtain ⟨t', ht', hr⟩ := outL_run a b hab R D S' (by simp [S', Function.update_apply, hab])
      refine ⟨1 + t' + 1, by simp; omega, ?_⟩
      have hb : Blk.run (outB a b) ((S a).head?, S) = ((S' a).head?, S') := by
        simp only [outB, TMC.B.popA, TMC.B.pushA, TMC.B.peekA, Blk.run, h']
        congr 1
        · simp [S', Function.update_apply, hab]
        · funext k; simp only [S', Function.update_apply]; split_ifs <;> simp_all
      have e : Function.update (Function.update S' a (false :: R)) b (D.reverse ++ S' b) =
          Function.update (Function.update S a (false :: R)) b ((x :: D).reverse ++ S b) := by
        funext k; simp only [S', Function.update_apply]; split_ifs <;> simp_all
      rw [← e]
      exact Run.whil_t (by simp [h', accSat]) (hb ▸ Run.blk _ _) hr

/-! ### in-place increment -/

theorem inc_eq : ∀ D : List Bool,
    List.replicate (D.takeWhile id).length false ++ true :: (D.dropWhile id).tail = NatOps.inc D
  | [] => rfl
  | false :: t => by simp [NatOps.inc]
  | true :: t => by
      simp only [List.takeWhile_cons, List.dropWhile_cons, id, ite_true, List.length_cons,
        List.replicate_succ, List.cons_append, NatOps.inc]
      rw [← inc_eq t]

def incB (X T : Fin n) : BB n := TMC.B.popA X (TMC.B.pushC T false (TMC.B.peekA X .done))

theorem incL_run (X T : Fin n) (hXT : X ≠ T) : ∀ (D : List Bool) (S : BS n), S X = D →
    ∃ t, t ≤ 2 * D.length + 1 ∧
      Run (.whil (accSat id) (.blk (incB X T)) : BP n) ((S X).head?, S)
        ((D.dropWhile id).head?, Function.update (Function.update S X (D.dropWhile id)) T
          (List.replicate (D.takeWhile id).length false ++ S T)) t
  | [], S, h => ⟨1, le_refl _, by
      refine Run.reto (Run.whil_f (by simp [h, accSat])) ?_
      simp only [List.dropWhile_nil, List.takeWhile_nil, List.length_nil, List.replicate_zero,
        List.nil_append, h, List.head?_nil]
      rw [upd_self_of S X [] h, Function.update_eq_self]⟩
  | false :: D, S, h => ⟨1, by simp, by
      refine Run.reto (Run.whil_f (by simp [h, accSat])) ?_
      simp only [List.dropWhile_cons, List.takeWhile_cons, id, Bool.false_eq_true, ite_false,
        List.length_nil, List.replicate_zero, List.nil_append, h]
      rw [upd_self_of S X _ h, Function.update_eq_self]⟩
  | true :: D, S, h => by
      let S' := Function.update (Function.update S X D) T (false :: S T)
      obtain ⟨t', ht', hr⟩ := incL_run X T hXT D S' (by simp [S', Function.update_apply, hXT])
      refine ⟨1 + t' + 1, by simp; omega, ?_⟩
      have hb : Blk.run (incB X T) ((S X).head?, S) = ((S' X).head?, S') := by
        simp only [incB, TMC.B.popA, TMC.B.pushC, TMC.B.peekA, Blk.run, h]
        congr 1
        · simp [S', Function.update_apply, hXT]
        · funext k; simp only [S', Function.update_apply]; split_ifs <;> simp_all
      have e : Function.update (Function.update S' X (D.dropWhile id)) T
            (List.replicate (D.takeWhile id).length false ++ S' T) =
          Function.update (Function.update S X ((true :: D).dropWhile id)) T
            (List.replicate ((true :: D).takeWhile id).length false ++ S T) := by
        funext k; simp only [S', Function.update_apply]
        split_ifs <;> simp_all [List.replicate_succ']
      rw [← e]
      simp only [List.dropWhile_cons, id, ite_true]
      exact Run.whil_t (by simp [h, accSat]) (hb ▸ Run.blk _ _) hr

def incP (X T : Fin n) : BP n :=
  .seq (.blk (TMC.B.peekA X .done)) (.seq (.whil (accSat id) (.blk (incB X T)))
    (.seq (.blk (TMC.B.popA X (TMC.B.pushC X true .done))) (moveTo T [X])))

theorem incP_run (X T : Fin n) (hXT : X ≠ T) (v : Option Bool) (S : BS n) (hT : S T = []) :
    ∃ t, t ≤ 4 * (S X).length + 6 ∧
      Run (incP X T) (v, S) (none, Function.update S X (NatOps.inc (S X))) t := by
  obtain ⟨D, hD⟩ : ∃ D, S X = D := ⟨_, rfl⟩
  rw [hD]
  have h1 := Run.blk (TMC.B.peekA X .done : BB n) (v, S)
  have e1 : Blk.run (TMC.B.peekA X .done : BB n) (v, S) = ((S X).head?, S) := by
    simp [TMC.B.peekA, Blk.run]
  rw [e1] at h1
  obtain ⟨t2, ht2, h2⟩ := incL_run X T hXT D S hD
  set S2 := Function.update (Function.update S X (D.dropWhile id)) T
    (List.replicate (D.takeWhile id).length false ++ S T) with hS2
  have h3 := Run.blk (TMC.B.popA X (TMC.B.pushC X true .done) : BB n) ((D.dropWhile id).head?, S2)
  set S3 := Function.update (Function.update S X (true :: (D.dropWhile id).tail)) T
    (List.replicate (D.takeWhile id).length false) with hS3
  have e3 : Blk.run (TMC.B.popA X (TMC.B.pushC X true .done) : BB n) ((D.dropWhile id).head?, S2) =
      ((D.dropWhile id).head?, S3) := by
    simp only [TMC.B.popA, TMC.B.pushC, Blk.run]
    congr 1
    · simp [hS2, Function.update_apply, hXT]
    · funext k; simp only [hS2, hS3, Function.update_apply]; split_ifs <;> simp_all
  rw [e3] at h3
  have h4 := moveTo_run T [X] (by simp [hXT.symm]) (by simp) ((D.dropWhile id).head?) S3
  have e4 : moveToS T [X] S3 = Function.update S X (NatOps.inc D) := by
    funext k; simp only [moveToS, hS3, Function.update_apply, List.mem_singleton]
    rw [← inc_eq D]
    split_ifs <;> simp_all
  rw [e4] at h4
  refine ⟨_, ?_, Run.seq h1 (Run.seq h2 (Run.seq h3 h4))⟩
  have l1 : (D.takeWhile id).length ≤ D.length := (List.takeWhile_prefix _).length_le
  simp [hS3, hXT.symm]
  omega

/-! ### counting a unary block into a binary counter -/

theorem length_inc_le : ∀ D : List Bool, (NatOps.inc D).length ≤ D.length + 1
  | [] => by simp [NatOps.inc]
  | false :: t => by simp [NatOps.inc]
  | true :: t => by simp [NatOps.inc]; exact length_inc_le t

theorem length_bits_le (m : ℕ) : (Nat.bits m).length ≤ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [NatOps.bits_succ]; exact (length_inc_le _).trans (by omega)

def cntL (U X T : Fin n) : BP n :=
  .whil (accSat id) (.seq (.blk (TMC.B.popA U .done)) (.seq (incP X T) (.blk (TMC.B.peekA U .done))))

theorem cntL_run (U X T : Fin n) (hUX : U ≠ X) (hUT : U ≠ T) (hXT : X ≠ T) (R : List Bool) :
    ∀ (a m : ℕ) (S : BS n), S U = List.replicate a true ++ false :: R → S X = Nat.bits m → S T = [] →
    ∃ t, t ≤ a * (4 * (m + a) + 9) + 1 ∧
      Run (cntL U X T) ((S U).head?, S)
        (some false, Function.update (Function.update S U (false :: R)) X (Nat.bits (m + a))) t
  | 0, m, S, hU, hX, _ => ⟨1, by simp, by
      have hU' : S U = false :: R := by simpa using hU
      refine Run.reto (Run.whil_f (by simp [hU', accSat])) ?_
      rw [hU', upd_self_of S U _ hU', Nat.add_zero, upd_self_of S X _ hX]; rfl⟩
  | a + 1, m, S, hU, hX, hT => by
      have hU' : S U = true :: (List.replicate a true ++ false :: R) := by
        simpa [List.replicate_succ] using hU
      let S1 := Function.update S U (List.replicate a true ++ false :: R)
      have h1 := Run.blk (TMC.B.popA U .done : BB n) ((S U).head?, S)
      have e1 : Blk.run (TMC.B.popA U .done : BB n) ((S U).head?, S) = (some true, S1) := by
        simp [TMC.B.popA, Blk.run, hU', S1]
      rw [e1] at h1
      obtain ⟨t2, ht2, h2⟩ := incP_run X T hXT (some true) S1 (by simp [S1, hUT.symm, hT])
      have hX1 : S1 X = Nat.bits m := by simp [S1, hUX.symm, hX]
      rw [hX1] at h2 ht2
      rw [← NatOps.bits_succ] at h2
      let S2 := Function.update S1 X (Nat.bits (m + 1))
      have h3 := Run.blk (TMC.B.peekA U .done : BB n) (none, S2)
      have e3 : Blk.run (TMC.B.peekA U .done : BB n) (none, S2) = ((S2 U).head?, S2) := by
        simp [TMC.B.peekA, Blk.run]
      rw [e3] at h3
      obtain ⟨t4, ht4, h4⟩ := cntL_run U X T hUX hUT hXT R a (m + 1) S2
        (by simp [S2, S1, hUX]) (by simp [S2]) (by simp [S2, S1, hXT.symm, hUT.symm, hT])
      have e : Function.update (Function.update S2 U (false :: R)) X (Nat.bits (m + 1 + a)) =
          Function.update (Function.update S U (false :: R)) X (Nat.bits (m + (a + 1))) := by
        rw [show m + 1 + a = m + (a + 1) by omega]
        funext k; simp only [S2, S1, Function.update_apply]; split_ifs <;> simp_all
      rw [e] at h4
      refine ⟨_, ?_, Run.whil_t (by simp [hU', accSat]) (Run.seq h1 (Run.seq h2 h3)) h4⟩
      have lb := length_bits_le m
      nlinarith

end TMC.Conv
