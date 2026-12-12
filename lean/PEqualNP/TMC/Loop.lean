import PEqualNP.TMC.Lib

/-! # Record loops

`loopP body`: while stack 0 is nonempty, run `body`. If stack 0 holds the concatenation of nonempty
records `rs` and each pass of `body` consumes exactly one record (from state `none` to state `none`,
with the other stacks going from `G i` to `G (i+1)`), the loop runs all `|rs|` passes and stops with
stack 0 empty. The time is the sum of the pass times plus `3` per pass plus `2`. -/

namespace TMC.Loop
open TMC Prog

variable {n : ℕ} [NeZero n]

/-- Load the head of stack 0 (if any) into the state. -/
def pk : BB n := .peek 0 (fun _ o => o) .done

def loopP (body : BP n) : BP n :=
  .seq (.blk pk) (.whil (fun v => v.isSome) (.seq (.blk (TMC.B.clr .done)) (.seq body (.blk pk))))

/-- Stack 0 holds the records from `i` on; the others are `G i`. -/
def St (rs : List (List Bool)) (G : ℕ → BS n) (i : ℕ) : BS n :=
  Function.update (G i) 0 (rs.drop i).flatten

theorem pk_run (v : Option Bool) (S : BS n) : Blk.run (pk : BB n) (v, S) = ((S 0).head?, S) := rfl

theorem head_St (rs : List (List Bool)) (hne : ∀ r ∈ rs, r ≠ []) (G : ℕ → BS n) (i : ℕ) :
    ((St rs G i 0).head?).isSome = decide (i < rs.length) := by
  simp only [St, Function.update_self]
  by_cases hi : i < rs.length
  · rw [List.drop_eq_getElem_cons hi]
    have := hne _ (List.getElem_mem hi)
    obtain ⟨x, l, hx⟩ := List.exists_cons_of_ne_nil this
    simp [hx, hi]
  · rw [List.drop_eq_nil_of_le (by omega)]; simp [hi]

/-- **Record loop.** -/
theorem loopP_run (body : BP n) (rs : List (List Bool)) (hne : ∀ r ∈ rs, r ≠ []) (G : ℕ → BS n)
    (T : ℕ → ℕ) (hb : ∀ i < rs.length, Run body (none, St rs G i) (none, St rs G (i + 1)) (T i))
    (v : Option Bool) :
    Run (loopP body) (v, St rs G 0) (((St rs G rs.length) 0).head?, St rs G rs.length)
      (1 + ((∑ i ∈ Finset.range rs.length, (T i + 2 + 1)) + 1)) := by
  have h0 := Run.blk (pk : BB n) (v, St rs G 0)
  rw [pk_run] at h0
  let F : ℕ → Option Bool × BS n := fun i => ((St rs G i 0).head?, St rs G i)
  have hw := Run.whil_iter (c := fun v : Option Bool => v.isSome)
    (body := .seq (.blk (TMC.B.clr .done)) (.seq body (.blk pk))) rs.length F (fun i => T i + 2)
    (fun i hi => ⟨by simp [F, head_St rs hne, hi], ?_⟩) (by simp [F, head_St rs hne])
  · exact Run.seq h0 hw
  · have c1 := Run.blk (TMC.B.clr .done : BB n) (F i)
    have e1 : Blk.run (TMC.B.clr .done : BB n) (F i) = (none, St rs G i) := rfl
    rw [e1] at c1
    have c3 := Run.blk (pk : BB n) (none, St rs G (i + 1))
    rw [pk_run] at c3
    refine (Run.seq c1 (Run.seq (hb i hi) c3)).retime ?_
    omega

end TMC.Loop
