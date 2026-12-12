import PEqualNP.TMC.StackOps

/-! # Demo: checking `a * y ≤ d` on every row of an unbounded stream

Records `(a, d)`; state `[y, acc]`; each pass sets `acc := acc * [a*y ≤ d]`, by a 17-op stack
script (`roll`, `dup`, `swap`, `push`, `mul`, `sub`). -/

namespace TMC.RowCheck
open TMC Prog TMC.Impl TMC.Side TMC.StackOps TMC.Fold PEqualNP.CircuitLowerBounds

theorem len_bin (op : ℕ → ℕ → ℕ) (ws : List ℕ) (h : 2 ≤ ws.length) : (bin op ws).length = ws.length - 1 := by
  match ws, h with | x :: y :: r, _ => simp [bin]
theorem len_dup (ws : List ℕ) (h : 1 ≤ ws.length) : (dupF ws).length = ws.length + 1 := by
  match ws, h with | x :: r, _ => simp [dupF]
theorem len_swap (ws : List ℕ) (h : 2 ≤ ws.length) : (swapF ws).length = ws.length := by
  match ws, h with | x :: y :: r, _ => simp [swapF]
theorem len_roll (j : ℕ) (ws : List ℕ) (h : j < ws.length) : (rollF j ws).length = ws.length := by
  simp [rollF]; omega

theorem four (ws : List ℕ) (h : ws.length = 4) : ∃ acc y a d, ws = [acc, y, a, d] := by
  match ws, h with | [acc, y, a, d], _ => exact ⟨acc, y, a, d, rfl⟩

/-- `acc * [a*y ≤ d]`, as the script computes it. -/
def ok (y a d : ℕ) : ℕ := 1 - ((a * y - d) - (a * y - d - 1))

macro "pq" : tactic => `(tactic| (intro ws h; obtain ⟨acc, y, a, d, hw⟩ := four ws h; subst hw; simp [rollF, dupF, swapF, bin]))

/-- The row-check step: `[acc, y, a, d] ↦ [acc * ok, y]`. -/
theorem step : ∃ (p : BP 8) (T : ℕ → ℕ), Monotone T ∧ ∀ acc y a d R, ∃ t,
    t ≤ T (encs [acc, y, a, d] ++ R).length ∧
    Go p (encs [acc, y, a, d] ++ R) (encs [acc * ok y a d, y] ++ R) t := by
  have mulL := LOp.ofBin (op := fun x y => x * y) mulImpl
  have subL := LOp.ofBin (op := fun x y => x - y) subImpl
  have s1 := (rollL 1).weaken (P' := fun ws => ws.length = 4) (fun ws h => by omega)
  have s2 := LOp.seq s1 dupL (by pq)
  have s3 := LOp.seq s2 (rollL 3) (by pq)
  have s4 := LOp.seq s3 mulL (by pq)
  have s5 := LOp.seq s4 (rollL 3) (by pq)
  have s6 := LOp.seq s5 swapL (by pq)
  have s7 := LOp.seq s6 subL (by pq)
  have s8 := LOp.seq s7 dupL (by pq)
  have s9 := LOp.seq s8 (pushL 1) (by pq)
  have s10 := LOp.seq s9 swapL (by pq)
  have s11 := LOp.seq s10 subL (by pq)
  have s12 := LOp.seq s11 swapL (by pq)
  have s13 := LOp.seq s12 subL (by pq)
  have s14 := LOp.seq s13 (pushL 1) (by pq)
  have s15 := LOp.seq s14 subL (by pq)
  have s16 := LOp.seq s15 (rollL 2) (by pq)
  have s17 := LOp.seq s16 mulL (by pq)
  have key : ∀ acc y a d, (fun ws => bin (fun x y => x * y) (rollF 2 (bin (fun x y => x - y)
      (1 :: bin (fun x y => x - y) (swapF (bin (fun x y => x - y) (swapF (1 :: dupF (bin (fun x y => x - y)
      (swapF (rollF 3 (bin (fun x y => x * y) (rollF 3 (dupF (rollF 1 ws)))))))))))))))
      [acc, y, a, d] = [acc * ok y a d, y] := by
    intro acc y a d; simp [rollF, dupF, swapF, bin, ok]
  exact ⟨_, _, s17.mT, fun acc y a d R => by
    obtain ⟨t, ht, hr⟩ := s17.go [acc, y, a, d] R rfl
    exact ⟨t, ht, by rw [← key acc y a d]; exact hr⟩⟩

theorem ok_eq (y a d : ℕ) : ok y a d = if a * y ≤ d then 1 else 0 := by
  unfold ok; split_ifs with h <;> omega

/-- Fold step on state `[y, acc]` and record `(a, d)`. -/
def g (zs : List ℕ) (r : ℕ × ℕ) : List ℕ :=
  match zs with
  | [y, acc] => [y, acc * ok y r.1 r.2]
  | _ => zs

def er (r : ℕ × ℕ) : List Bool := encs [r.1, r.2]

theorem fold_g (y : ℕ) : ∀ (rows : List (ℕ × ℕ)) (acc : ℕ),
    rows.foldl g [y, acc] = [y, acc * if (∀ r ∈ rows, r.1 * y ≤ r.2) then 1 else 0]
  | [], acc => by simp
  | r :: rows, acc => by
    rw [List.foldl_cons, show g [y, acc] r = [y, acc * ok y r.1 r.2] from rfl, fold_g y rows, ok_eq]
    have hc : (∀ r' ∈ r :: rows, r'.1 * y ≤ r'.2) ↔ (r.1 * y ≤ r.2 ∧ ∀ r' ∈ rows, r'.1 * y ≤ r'.2) :=
      List.forall_mem_cons
    by_cases h1 : r.1 * y ≤ r.2 <;> by_cases h2 : ∀ r ∈ rows, r.1 * y ≤ r.2
    · rw [if_pos h1, if_pos h2, if_pos (hc.2 ⟨h1, h2⟩)]; simp
    · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 (hc.1 h).2)]; simp
    · rw [if_neg h1, if_pos h2, if_neg (fun h => h1 (hc.1 h).1)]; simp
    · rw [if_neg h1, if_neg h2, if_neg (fun h => h1 (hc.1 h).1)]; simp

/-- **Demo**: for a fixed `y`, decide `a * y ≤ d` for every row `(a, d)` of a stream of any length,
as one timed machine (output `[y, 1]` if all rows pass, else `[y, 0]`). -/
theorem rowCheck_time (y : ℕ) : ∃ T : ℕ → ℕ, PEqualNP.Library.ComputableInTime
    (fun rows : List (ℕ × ℕ) => rows.flatMap er) encs
    (fun rows => [y, if (∀ r ∈ rows, r.1 * y ≤ r.2) then 1 else 0]) T := by
  obtain ⟨p, T, mT, hp⟩ := step
  have hS : Step er g 2 p T := by
    refine ⟨fun zs r R hz => ?_, mT⟩
    match zs, hz with
    | [y', acc], _ =>
      have := hp acc y' r.1 r.2 R
      simpa [encs, er, g, List.append_assoc] using this
  have hB : ∀ (rows : List (ℕ × ℕ)) i, i ≤ rows.length →
      (encs (stt g [y, 1] rows i)).length ≤ (fun _ => (encodeNat y).length + 3) (rows.flatMap er).length := by
    intro rows i _
    simp only [stt, fold_g]
    split_ifs <;> simp [encs, encodeNat, Nat.bits]
  have h := TMC.FoldMain.foldMain_time er g hS
    (fun zs r hz => by match zs, hz with | [_, _], _ => rfl)
    (fun r => by simp [er, encs, encodeNat])
    [y, 1] rfl (fun _ => (encodeNat y).length + 3) (fun _ _ _ => le_rfl) hB
  simp only [fold_g, one_mul] at h
  exact ⟨_, h⟩

end TMC.RowCheck