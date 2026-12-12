import PEqualNP.Library.Machines.Transducer
import PEqualNP.Defs.CircuitLowerBounds

/-!
# TMC number operations: arithmetic on `encodeNat` by finite-state transducers

`encodeNat m = (Nat.bits m).flatMap (fun b => [true, b]) ++ [false]` (least significant bit first).
-/

namespace TMC.NatOps
open PEqualNP.CircuitLowerBounds PEqualNP.Library.Machines

/-- Increment on a little-endian bit list. -/
def inc : List Bool → List Bool
  | [] => [true]
  | false :: t => true :: t
  | true :: t => false :: inc t

theorem bits_succ (m : ℕ) : Nat.bits (m + 1) = inc (Nat.bits m) := by
  induction m using Nat.binaryRec with
  | zero => simp [inc]
  | bit b k ih =>
    cases b
    · -- m = 2k: m + 1 = bit true k
      have h1 : Nat.bit false k + 1 = Nat.bit true k := by simp [Nat.bit]
      rw [h1, Nat.bits_append_bit _ _ (by simp)]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [inc]
      · rw [Nat.bits_append_bit _ _ (by intro h; omega)]; rfl
    · -- m = 2k+1: m + 1 = bit false (k+1)
      have h1 : Nat.bit true k + 1 = Nat.bit false (k + 1) := by simp [Nat.bit]; omega
      rw [h1, Nat.bits_append_bit _ _ (by simp), Nat.bits_append_bit _ _ (by simp), ih]
      rfl

/-- Transducer states: `wait c` expects a marker, `bit c` expects a bit (carry `c`), `done`. -/
inductive St | wait (c : Bool) | bit (c : Bool) | done
  deriving DecidableEq, Fintype

/-- One step of the incrementer. -/
def δ : St → Bool → St × Option Bool × Option Bool
  | .wait c, true => (.bit c, none, none)
  | .wait c, false => (.done, if c then some true else none, if c then some true else none)
  | .bit c, b => (.wait (b && c), some true, some (b != c))
  | .done, _ => (.done, none, none)

def fin : St → Option Bool
  | .done => some false
  | _ => none

/-- The pairs of an incremented list with carry. -/
def incc : Bool → List Bool → List Bool
  | false, l => l
  | true, l => inc l

theorem run_pairs (c : Bool) (xs : List Bool) :
    fstRun2 δ fin (.wait c) (xs.flatMap (fun b => [true, b]) ++ [false]) =
      (incc c xs).flatMap (fun b => [true, b]) ++ [false] := by
  induction xs generalizing c with
  | nil => cases c <;> simp [fstRun2, δ, fin, incc, inc]
  | cons b t ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, fstRun2, δ]
    rw [ih]
    cases b <;> cases c <;> simp [incc, inc]

/-- Increment is polynomial-time on `encodeNat`. -/
theorem succ_polyTime : PEqualNP.Library.ComputableInPolyTime encodeNat encodeNat (· + 1) := by
  refine fst2_polyTime encodeNat encodeNat (· + 1) δ fin (.wait true) (fun m => ?_)
  simp only [encodeNat]
  rw [run_pairs, bits_succ]
  rfl

end TMC.NatOps

#print axioms TMC.NatOps.succ_polyTime
