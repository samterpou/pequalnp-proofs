import PEqualNP.TMC.Side

/-! # Folding an in-place step over a stream of records

State: `K` numbers in the side store. Records: on stack 0. Each pass loads the state, runs an
`Impl` step on `(state, record)`, and stores the new state. The loop computes `rs.foldl g z₀`. -/

namespace TMC.Fold
open TMC Prog TMC.Impl TMC.Side TMC.Loop PEqualNP.CircuitLowerBounds

def body (K : ℕ) (p : BP 8) : BP 9 :=
  .seq (moveN (8 : Fin 9) 0 2 K) (.seq (up p) (moveN (0 : Fin 9) 8 2 K))

def foldP (K : ℕ) (p : BP 8) : BP 9 := loopP (body K p)

theorem len_encs (xs : List ℕ) : (encs xs).length = xs.foldr (fun x t => 2 * (Nat.bits x).length + 1 + t) 0 := by
  induction xs with
  | nil => simp [encs]
  | cons x xs ih =>
    simp only [encs, List.flatMap_cons, List.length_append, List.foldr_cons] at ih ⊢
    rw [ih, TMC.Impl.len_enc]

theorem move_time (xs : List ℕ) :
    xs.foldr (fun x t => 4 * (Nat.bits x).length + 8 + t) 1 ≤ 2 * (encs xs).length + 8 * xs.length + 1 := by
  rw [len_encs]
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.foldr_cons, List.length_cons] at ih ⊢; omega

theorem encs_append (xs ys : List ℕ) : encs (xs ++ ys) = encs xs ++ encs ys := by
  simp [encs]

theorem encs_reverse_len (xs : List ℕ) : (encs xs.reverse).length = (encs xs).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons, encs_append, List.length_append, ih]
    simp [encs]; omega

theorem flatten_map {ρ : Type} (er : ρ → List Bool) (l : List ρ) : (l.map er).flatten = l.flatMap er := by
  induction l <;> simp_all

theorem len_drop_flatMap {ρ : Type} (er : ρ → List Bool) :
    ∀ (l : List ρ) (i : ℕ), ((l.drop i).flatMap er).length ≤ (l.flatMap er).length
  | [], i => by simp
  | x :: l, 0 => le_rfl
  | x :: l, i + 1 => by
    have := len_drop_flatMap er l i
    simp only [List.drop_succ_cons, List.flatMap_cons, List.length_append]; omega

variable {ρ : Type} (er : ρ → List Bool) (g : List ℕ → ρ → List ℕ)

/-- The state after the first `i` records. -/
def stt (z₀ : List ℕ) (rs : List ρ) (i : ℕ) : List ℕ := (rs.take i).foldl g z₀

theorem stt_succ (z₀ : List ℕ) (rs : List ρ) (i : ℕ) (hi : i < rs.length) :
    stt g z₀ rs (i + 1) = g (stt g z₀ rs i) rs[i] := by
  unfold stt
  rw [List.take_succ, List.getElem?_eq_getElem hi, List.foldl_append]
  rfl

/-- A fold step on `K`-number states: rewrites `encs zs.reverse ++ er r ++ R` to
`encs (g zs r).reverse ++ R` whenever `zs` has length `K`. -/
structure Step (K : ℕ) (p : BP 8) (T : ℕ → ℕ) : Prop where
  go : ∀ zs r R, zs.length = K → ∃ t, t ≤ T (encs zs.reverse ++ er r ++ R).length ∧
    Go p (encs zs.reverse ++ er r ++ R) (encs (g zs r).reverse ++ R) t
  mT : Monotone T

theorem Impl.toStep {K : ℕ} {p : BP 8} {T L : ℕ → ℕ}
    (hp : Impl p (fun q : List ℕ × ρ => encs q.1.reverse ++ er q.2) encs
      (fun q => (g q.1 q.2).reverse) T L) : Step er g K p T :=
  ⟨fun zs r R _ => hp.go (zs, r) R, hp.mT⟩

/-- **Fold loop.** -/
theorem foldP_run {K : ℕ} {p : BP 8} {T : ℕ → ℕ}
    (hp : Step er g K p T)
    (hK : ∀ zs r, zs.length = K → (g zs r).length = K)
    (hne : ∀ r, er r ≠ [])
    (z₀ : List ℕ) (hz₀ : z₀.length = K) (rs : List ρ) (B : ℕ)
    (hB : ∀ i ≤ rs.length, (encs (stt g z₀ rs i)).length ≤ B) (v : Option Bool) :
    ∃ t, t ≤ rs.length * (T (B + (rs.flatMap er).length) + 4 * B + 16 * K + 5) + 2 ∧
      Run (foldP K p) (v, S9 (rs.flatMap er) (encs z₀))
        (none, S9 [] (encs (rs.foldl g z₀))) t := by
  have hlen : ∀ i, (stt g z₀ rs i).length = K := by
    intro i; unfold stt
    induction (rs.take i) using List.reverseRecOn with
    | nil => simpa using hz₀
    | append_singleton l r ih => rw [List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]; exact hK _ _ ih
  let G : ℕ → BS 9 := fun i j => if j = 8 then encs (stt g z₀ rs i) else []
  have hSt : ∀ i, St (rs.map er) G i = S9 ((rs.drop i).flatMap er) (encs (stt g z₀ rs i)) := by
    intro i; funext k
    simp only [St, S9, G, ← List.map_drop, flatten_map]
  -- per-pass runs
  have pass : ∀ i (hi : i < rs.length), ∃ t, t ≤ T (B + (rs.flatMap er).length) + 4 * B + 16 * K + 2 ∧
      Run (body K p) (none, St (rs.map er) G i) (none, St (rs.map er) G (i + 1)) t := by
    intro i hi
    rw [hSt, hSt]
    set zs := stt g z₀ rs i
    set r := rs[i]
    set X := (rs.drop (i + 1)).flatMap er
    have hdrop : (rs.drop i).flatMap er = er r ++ X := by
      rw [List.drop_eq_getElem_cons hi, List.flatMap_cons]
    rw [hdrop]
    have l1 := load_run zs (er r ++ X) none
    rw [hlen i] at l1
    obtain ⟨t2, ht2, r2⟩ := hp.go zs r X (hlen i)
    have u2 := up_go [] r2
    have l3 := store_run (g zs r).reverse X none
    rw [List.length_reverse, hK _ _ (hlen i), List.reverse_reverse] at l3
    have hnext : stt g z₀ rs (i + 1) = g zs r := stt_succ g z₀ rs i hi
    rw [hnext]
    refine ⟨_, ?_, Run.seq l1 (Run.seq (by simpa [List.append_assoc] using u2) l3)⟩
    -- time
    have m1 := move_time zs
    have m3 := move_time (g zs r).reverse
    have bz : (encs zs).length ≤ B := hB i hi.le
    have bz' : (encs (g zs r)).length ≤ B := by rw [← hnext]; exact hB (i + 1) hi
    rw [encs_reverse_len, List.length_reverse, hK _ _ (hlen i)] at m3
    rw [hlen i] at m1
    have hin : (encs zs.reverse ++ er r ++ X).length ≤ B + (rs.flatMap er).length := by
      have : (er r ++ X).length ≤ (rs.flatMap er).length := by
        rw [← hdrop]; exact len_drop_flatMap er rs i
      simp only [List.length_append, encs_reverse_len] at this ⊢; omega
    have := hp.mT hin
    have ht2' : t2 ≤ T (encs zs.reverse ++ er r ++ X).length := ht2
    omega
  choose tt htt hrun using pass
  let T' : ℕ → ℕ := fun i => if h : i < rs.length then tt i h else 0
  have hl := loopP_run (body K p) (rs.map er) (by simpa using fun r _ => hne r) G T'
    (fun i hi => by
      have hi' : i < rs.length := by simpa using hi
      simpa [T', hi'] using hrun i hi') v
  rw [hSt, hSt] at hl
  simp only [List.length_map] at hl
  have hfin : stt g z₀ rs rs.length = rs.foldl g z₀ := by simp [stt]
  rw [hfin, List.drop_length] at hl
  simp only [List.flatMap_nil, S9, Function.update_self, List.head?_nil] at hl
  refine ⟨_, ?_, hl⟩
  have : ∑ i ∈ Finset.range rs.length, (T' i + 2 + 1) ≤
      ∑ _i ∈ Finset.range rs.length, (T (B + (rs.flatMap er).length) + 4 * B + 16 * K + 5) := by
    apply Finset.sum_le_sum; intro i hi
    have hi' : i < rs.length := Finset.mem_range.1 hi
    simp only [T', hi', dite_true]; have := htt i hi'; omega
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at this
  omega

end TMC.Fold
