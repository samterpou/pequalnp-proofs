import PEqualNP.TMC.RowCheckIn

/-! # k-dimensional row check: `Σ a_i y_i ≤ d` on every row of a stream, `y` read from the input -/

namespace TMC.DotK
open TMC Prog TMC.Impl TMC.Side TMC.Fold TMC.StackOps TMC.RowCheck PEqualNP.CircuitLowerBounds

theorem len_bury (j : ℕ) (ws : List ℕ) (h : j < ws.length) : (buryF j ws).length = ws.length := by
  match ws, h with
  | x :: ws, h => simp only [List.length_cons] at h; simp [buryF]; omega

/-- One dot-product pass: `s :: acc :: Y ++ a :: rest ↦ (a * Y[i] + s) :: acc :: Y ++ rest`. -/
def itF (k i : ℕ) (ws : List ℕ) : List ℕ :=
  bin (fun x y => x + y) (bin (fun x y => x * y) (rollF (k + 3) (buryF (3 + i) (dupF (rollF (2 + i) ws)))))

theorem itL (k i : ℕ) (hi : i < k) : ∃ p T L, LOp p (itF k i) (fun ws => k + 3 ≤ ws.length) T L := by
  have mulL := LOp.ofBin (op := fun x y => x * y) mulImpl
  have addL := LOp.ofBin (op := fun x y => x + y) addImpl
  have s1 := (rollL (2 + i)).weaken (P' := fun ws => k + 3 ≤ ws.length) (fun ws h => by (try simp only at h ⊢); omega)
  have s2 := LOp.seq s1 dupL (fun ws h => by
    (try simp only at h ⊢); simp (disch := omega) only [len_roll]; omega)
  have s3 := LOp.seq s2 (buryL (3 + i)) (fun ws h => by
    (try simp only at h ⊢)
    have h1 : (rollF (2 + i) ws).length = ws.length := len_roll _ _ (by omega)
    rw [len_dup _ (by omega), h1]; omega)
  have s4 := LOp.seq s3 (rollL (k + 3)) (fun ws h => by
    (try simp only at h ⊢)
    have h1 : (rollF (2 + i) ws).length = ws.length := len_roll _ _ (by omega)
    have h2 : (dupF (rollF (2 + i) ws)).length = ws.length + 1 := by rw [len_dup _ (by omega), h1]
    rw [len_bury _ _ (by omega), h2]; omega)
  have s5 := LOp.seq s4 mulL (fun ws h => by
    (try simp only at h ⊢)
    have h1 : (rollF (2 + i) ws).length = ws.length := len_roll _ _ (by omega)
    have h2 : (dupF (rollF (2 + i) ws)).length = ws.length + 1 := by rw [len_dup _ (by omega), h1]
    have h3 : (buryF (3 + i) (dupF (rollF (2 + i) ws))).length = ws.length + 1 := by rw [len_bury _ _ (by omega), h2]
    rw [len_roll _ _ (by omega), h3]; omega)
  have s6 := LOp.seq s5 addL (fun ws h => by
    (try simp only at h ⊢)
    have h1 : (rollF (2 + i) ws).length = ws.length := len_roll _ _ (by omega)
    have h2 : (dupF (rollF (2 + i) ws)).length = ws.length + 1 := by rw [len_dup _ (by omega), h1]
    have h3 : (buryF (3 + i) (dupF (rollF (2 + i) ws))).length = ws.length + 1 := by rw [len_bury _ _ (by omega), h2]
    have h4 : (rollF (k + 3) (buryF (3 + i) (dupF (rollF (2 + i) ws)))).length = ws.length + 1 := by
      rw [len_roll _ _ (by omega), h3]
    rw [len_bin _ _ (by omega), h4]; omega)
  exact ⟨_, _, _, s6⟩

theorem len_itF (k i : ℕ) (hi : i < k) (ws : List ℕ) (h : k + 3 ≤ ws.length) :
    (itF k i ws).length = ws.length - 1 := by
  have h1 : (rollF (2 + i) ws).length = ws.length := len_roll _ _ (by omega)
  have h2 : (dupF (rollF (2 + i) ws)).length = ws.length + 1 := by rw [len_dup _ (by omega), h1]
  have h3 : (buryF (3 + i) (dupF (rollF (2 + i) ws))).length = ws.length + 1 := by rw [len_bury _ _ (by omega), h2]
  have h4 : (rollF (k + 3) (buryF (3 + i) (dupF (rollF (2 + i) ws)))).length = ws.length + 1 := by
    rw [len_roll _ _ (by omega), h3]
  unfold itF
  rw [len_bin _ _ (by rw [len_bin _ _ (by omega), h4]; omega), len_bin _ _ (by omega), h4]; omega

theorem itF_eq (k i s acc a : ℕ) (Y rest : List ℕ) (hY : Y.length = k) (hi : i < k) :
    itF k i (s :: acc :: (Y ++ a :: rest)) = (a * Y[i] + s) :: acc :: (Y ++ rest) := by
  have hsp : Y = Y.take i ++ Y[i] :: Y.drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i Y]
    rw [List.drop_eq_getElem_cons (by omega)]
  have l1 : (Y.take i).length = i := by simp; omega
  set Y1 := Y.take i
  set y := Y[i]
  set Y2 := Y.drop (i + 1)
  have e1 : rollF (2 + i) (s :: acc :: (Y ++ a :: rest)) = y :: ((s :: acc :: Y1) ++ (Y2 ++ a :: rest)) := by
    have := rollF_app (s :: acc :: Y1) (Y2 ++ a :: rest) y
    rw [show (s :: acc :: Y1).length = 2 + i by simp [l1]; omega] at this
    rw [← this, hsp]; simp
  have e3 : buryF (3 + i) (dupF (y :: ((s :: acc :: Y1) ++ (Y2 ++ a :: rest)))) =
      (y :: s :: acc :: Y1) ++ y :: (Y2 ++ a :: rest) := by
    have := buryF_app (y :: s :: acc :: Y1) (Y2 ++ a :: rest) y
    rw [show (y :: s :: acc :: Y1).length = 3 + i by simp [l1]; omega] at this
    rw [← this]; rfl
  have e4 : rollF (k + 3) ((y :: s :: acc :: Y1) ++ y :: (Y2 ++ a :: rest)) = a :: (y :: s :: acc :: (Y ++ rest)) := by
    have := rollF_app (y :: s :: acc :: (Y1 ++ y :: Y2)) rest a
    rw [show (y :: s :: acc :: (Y1 ++ y :: Y2)).length = k + 3 by rw [← hY, hsp]; simp] at this
    rw [show (y :: s :: acc :: Y1) ++ y :: (Y2 ++ a :: rest) = (y :: s :: acc :: (Y1 ++ y :: Y2)) ++ a :: rest by simp,
      this, hsp]; simp
  unfold itF
  rw [e1, e3, e4]; simp [bin]

def dotS (as Y : List ℕ) (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, as.getD i 0 * Y.getD i 0

def dotF (k : ℕ) : ℕ → List ℕ → List ℕ
  | 0, ws => 0 :: ws
  | n + 1, ws => itF k n (dotF k n ws)

theorem len_dotF (k : ℕ) (ws : List ℕ) (hw : ws.length = 2 * k + 2) :
    ∀ n, n ≤ k → (dotF k n ws).length = 2 * k + 3 - n
  | 0, _ => by simp [dotF, hw]
  | n + 1, h => by
    have ih := len_dotF k ws hw n (by omega)
    simp only [dotF]; rw [len_itF k n (by omega) _ (by omega), ih]; omega

theorem dotL (k : ℕ) : ∀ n, n ≤ k → ∃ p T L, LOp p (dotF k n) (fun ws => ws.length = 2 * k + 2) T L
  | 0, _ => ⟨_, _, _, (pushL 0).weaken (fun _ _ => trivial)⟩
  | n + 1, h => by
    obtain ⟨p, T, L, hp⟩ := dotL k n (by omega)
    obtain ⟨q, T', L', hq⟩ := itL k n (by omega)
    rw [show dotF k (n + 1) = fun ws => itF k n (dotF k n ws) from funext fun _ => rfl]
    exact ⟨_, _, _, LOp.seq hp hq (fun ws hw => by
      show k + 3 ≤ (dotF k n ws).length; rw [len_dotF k ws hw n (by omega)]; omega)⟩

theorem dotF_eq (k acc d : ℕ) (Y as : List ℕ) (hY : Y.length = k) (ha : as.length = k) :
    ∀ n, n ≤ k → dotF k n (acc :: (Y ++ (as ++ [d]))) = dotS as Y n :: acc :: (Y ++ (as.drop n ++ [d]))
  | 0, _ => by simp [dotF, dotS]
  | n + 1, h => by
    simp only [dotF]
    rw [dotF_eq k acc d Y as hY ha n (by omega)]
    have hd : as.drop n ++ [d] = as[n]'(by omega) :: (as.drop (n + 1) ++ [d]) := by
      have := List.drop_eq_getElem_cons (show n < as.length by omega)
      rw [this, List.cons_append]
    rw [hd, itF_eq k n _ acc _ Y _ hY (by omega)]
    congr 1
    simp only [dotS, Finset.sum_range_succ, List.getD_eq_getElem _ _ (show n < as.length by omega),
      List.getD_eq_getElem _ _ (show n < Y.length by omega)]
    ring

theorem three (ws : List ℕ) (h : 3 ≤ ws.length) : ∃ a b c Y, ws = a :: b :: c :: Y := by
  match ws, h with | a :: b :: c :: Y, _ => exact ⟨a, b, c, Y, rfl⟩

macro "pq3" : tactic => `(tactic| (intro ws h; obtain ⟨a, b, c, Y, hw⟩ := three ws h; subst hw; simp [dupF, swapF, bin]; try omega))

/-- `[1]` iff `s ≤ d`. -/
def ind (s d : ℕ) : ℕ := 1 - ((s - d) - (s - d - 1))

theorem ind_eq (s d : ℕ) : ind s d = if s ≤ d then 1 else 0 := by
  unfold ind; split_ifs with h <;> omega

/-- The step for dimension `k`: `acc :: Y ++ as ++ [d] ↦ (ind (as·Y) d * acc) :: Y`. -/
theorem stepK (k : ℕ) : ∃ (p : BP 8) (T : ℕ → ℕ), Monotone T ∧ ∀ acc d (Y as : List ℕ) R,
    Y.length = k → as.length = k → ∃ t, t ≤ T (encs (acc :: (Y ++ (as ++ [d]))) ++ R).length ∧
    Go p (encs (acc :: (Y ++ (as ++ [d]))) ++ R) (encs ((ind (dotS as Y k) d * acc) :: Y) ++ R) t := by
  have mulL := LOp.ofBin (op := fun x y => x * y) mulImpl
  have subL := LOp.ofBin (op := fun x y => x - y) subImpl
  have r1 := swapL.weaken (P' := fun ws => 3 ≤ ws.length) (fun ws h => by (try simp only at h ⊢); omega)
  have r2 := LOp.seq r1 subL (by pq3)
  have r3 := LOp.seq r2 dupL (by pq3)
  have r4 := LOp.seq r3 (pushL 1) (by pq3)
  have r5 := LOp.seq r4 swapL (by pq3)
  have r6 := LOp.seq r5 subL (by pq3)
  have r7 := LOp.seq r6 swapL (by pq3)
  have r8 := LOp.seq r7 subL (by pq3)
  have r9 := LOp.seq r8 (pushL 1) (by pq3)
  have r10 := LOp.seq r9 subL (by pq3)
  have r11 := LOp.seq r10 mulL (by pq3)
  have t1 := LOp.seq (rollL (k + 2)) r11 (fun ws h => by
    (try simp only at h ⊢); rw [len_roll _ _ h]; omega)
  obtain ⟨p1, T1, L1, h1⟩ := dotL k k le_rfl
  have all := LOp.seq h1 t1 (fun ws hw => by
    show k + 2 < (dotF k k ws).length; rw [len_dotF k ws hw k le_rfl]; omega)
  exact ⟨_, _, all.mT, fun acc d Y as R hY ha => by
    have hw : (acc :: (Y ++ (as ++ [d]))).length = 2 * k + 2 := by simp [hY, ha]; omega
    obtain ⟨t, ht, hr⟩ := all.go _ R hw
    refine ⟨t, ht, ?_⟩
    convert hr using 2
    show _ = _
    try simp only []
    rw [dotF_eq k acc d Y as hY ha k le_rfl]
    have e : dotS as Y k :: acc :: (Y ++ (as.drop k ++ [d])) = (dotS as Y k :: acc :: Y) ++ d :: [] := by
      simp [ha]
    have e2 := rollF_app (dotS as Y k :: acc :: Y) [] d
    rw [show (dotS as Y k :: acc :: Y).length = k + 2 by simp [hY]] at e2
    rw [e, e2]
    simp [dupF, swapF, bin, ind]⟩

def er (k : ℕ) (r : (Fin k → ℕ) × ℕ) : List Bool := encs (List.ofFn r.1 ++ [r.2])

def gK (k : ℕ) (zs : List ℕ) (r : (Fin k → ℕ) × ℕ) : List ℕ :=
  match zs.reverse with
  | acc :: Y => ((ind (dotS (List.ofFn r.1) Y k) r.2 * acc) :: Y).reverse
  | [] => zs

theorem dotS_ofFn (k : ℕ) (a v : Fin k → ℕ) : dotS (List.ofFn a) (List.ofFn v) k = ∑ i : Fin k, a i * v i := by
  unfold dotS
  rw [← Fin.sum_univ_eq_sum_range (fun i => (List.ofFn a).getD i 0 * (List.ofFn v).getD i 0)]
  simp

theorem fold_gK (k : ℕ) (v : Fin k → ℕ) : ∀ (rows : List ((Fin k → ℕ) × ℕ)) (acc : ℕ),
    rows.foldl (gK k) ((List.ofFn v).reverse ++ [acc]) =
      (List.ofFn v).reverse ++ [acc * if (∀ r ∈ rows, ∑ i, r.1 i * v i ≤ r.2) then 1 else 0]
  | [], acc => by simp
  | r :: rows, acc => by
    have hg : gK k ((List.ofFn v).reverse ++ [acc]) r =
        (List.ofFn v).reverse ++ [ind (∑ i, r.1 i * v i) r.2 * acc] := by
      simp [gK, dotS_ofFn]
    rw [List.foldl_cons, hg, fold_gK k v rows, ind_eq]
    have hc : (∀ r' ∈ r :: rows, ∑ i, r'.1 i * v i ≤ r'.2) ↔
        ((∑ i, r.1 i * v i ≤ r.2) ∧ ∀ r' ∈ rows, ∑ i, r'.1 i * v i ≤ r'.2) := List.forall_mem_cons
    by_cases h1 : ∑ i, r.1 i * v i ≤ r.2 <;> by_cases h2 : ∀ r ∈ rows, ∑ i, r.1 i * v i ≤ r.2
    · rw [if_pos h1, if_pos h2, if_pos (hc.2 ⟨h1, h2⟩)]; simp
    · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 (hc.1 h).2)]; simp
    · rw [if_neg h1, if_pos h2, if_neg (fun h => h1 (hc.1 h).1)]; simp
    · rw [if_neg h1, if_neg h2, if_neg (fun h => h1 (hc.1 h).1)]; simp

/-- **k-dimensional row check**: input a point `y ∈ ℕ^k` then rows `(a, d)`; output `y` (reversed)
and `1` iff `Σ a_i y_i ≤ d` for every row. One timed machine for each `k`. -/
theorem rowCheckK_time (k : ℕ) : ∃ T : ℕ → ℕ, PEqualNP.Library.ComputableInTime
    (fun q : (Fin k → ℕ) × List ((Fin k → ℕ) × ℕ) => encs (List.ofFn q.1) ++ q.2.flatMap (er k)) encs
    (fun q => (List.ofFn q.1).reverse ++ [if (∀ r ∈ q.2, ∑ i, r.1 i * q.1 i ≤ r.2) then 1 else 0]) T := by
  obtain ⟨p, T, mT, hp⟩ := stepK k
  have hS : Step (er k) (gK k) (k + 1) p T := by
    refine ⟨fun zs r R hz => ?_, mT⟩
    cases h : zs.reverse with
    | nil => have := congrArg List.length h; simp only [List.length_reverse, List.length_nil] at this; omega
    | cons acc Y =>
      have hY : Y.length = k := by have := congrArg List.length h; simp at this; omega
      obtain ⟨t, ht, hr⟩ := hp acc r.2 Y (List.ofFn r.1) R hY (by simp)
      have e1 : encs (acc :: Y) ++ er k r ++ R = encs (acc :: (Y ++ (List.ofFn r.1 ++ [r.2]))) ++ R := by
        simp [encs, er]
      have e2 : (gK k zs r).reverse = ind (dotS (List.ofFn r.1) Y k) r.2 * acc :: Y := by
        simp [gK, h]
      rw [e1, e2]; exact ⟨t, ht, hr⟩
  have hB : ∀ (v : Fin k → ℕ) (rows : List ((Fin k → ℕ) × ℕ)) i, i ≤ rows.length →
      (encs (stt (gK k) ((List.ofFn v).reverse ++ [1]) rows i)).length ≤
        (fun N => N + 3) (encs (List.ofFn v) ++ rows.flatMap (er k)).length := by
    intro v rows i _
    simp only [stt, fold_gK]
    have hr : (encs (List.ofFn v).reverse).length = (encs (List.ofFn v)).length := encs_reverse_len _
    split_ifs <;> simp [encs, encodeNat, Nat.bits, List.flatMap_append] at hr ⊢ <;> omega
  have h := TMC.FoldIn.foldIn_time (j := k) (er k) (gK k) hS
    (fun zs r hz => by
      cases h : zs.reverse with
      | nil => have := congrArg List.length h; simp only [List.length_reverse, List.length_nil] at this; omega
      | cons acc Y =>
        have := congrArg List.length h; simp at this
        simp [gK, h]; omega)
    (fun r => by simp [er, encs, encodeNat])
    [1] (by simp) (fun N => N + 3) (fun _ _ h => by simp only; omega) hB
  simp only [fold_gK, one_mul] at h
  exact ⟨_, h⟩

end TMC.DotK
