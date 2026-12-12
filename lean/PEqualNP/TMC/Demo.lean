import PEqualNP.TMC.Lib
import PEqualNP.TMC.Wrap

namespace TMC
open Prog

/-- End-to-end: list reversal is computable in time `2n + 3` on Mathlib TM2 machines. -/
theorem reverse_computable :
    PEqualNP.Library.ComputableInTime (fun x : List Bool => x) (fun x : List Bool => x)
      List.reverse (fun n => 2 * n + 3) := by
  refine computableInTime (Γ := fun _ : Fin 2 => Bool) (σ := Option Bool) _ _ _ (move 0 1) 0 1 none
    (Equiv.refl _) (Equiv.refl _) _ (fun x => ⟨2 * x.length + 2, by omega, ?_⟩)
  have h := move_run (0 : Fin 2) 1 (by decide) none (initS 0 (x.map (Equiv.refl Bool).symm))
  refine Run.reto (h.retime (by simp)) ?_
  congr 1
  funext k
  fin_cases k <;> simp [initS, Function.update_apply]

end TMC

#print axioms TMC.reverse_computable
