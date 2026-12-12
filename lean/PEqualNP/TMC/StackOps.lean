import PEqualNP.TMC.FoldMain

/-! # Stack scripts over lists of numbers

`LOp p F P T L`: on any stack `encs ws ++ R` with `P ws`, program `p` leaves `encs (F ws) ++ R`
within `T N` steps (`N` = total length), the new total length at most `L N`. Scripts compose with
`LOp.seq`. Ops: binary arithmetic, `dup`, `swap`, `push k`, and `roll j` (bring the number below the
top `j` to the top). -/

namespace TMC.StackOps
open TMC Prog TMC.Impl TMC.Side TMC.MoveNat PEqualNP.CircuitLowerBounds

structure LOp (p : BP 8) (F : List ℕ → List ℕ) (P : List ℕ → Prop) (T L : ℕ → ℕ) : Prop where
  go : ∀ ws R, P ws → ∃ t, t ≤ T (encs ws ++ R).length ∧ Go p (encs ws ++ R) (encs (F ws) ++ R) t
  len : ∀ ws R, P ws → (encs (F ws) ++ R).length ≤ L (encs ws ++ R).length
  mT : Monotone T
  mL : Monotone L

theorem LOp.seq {p q : BP 8} {F G : List ℕ → List ℕ} {P Q : List ℕ → Prop} {T₁ L₁ T₂ L₂ : ℕ → ℕ}
    (h₁ : LOp p F P T₁ L₁) (h₂ : LOp q G Q T₂ L₂) (hPQ : ∀ ws, P ws → Q (F ws)) :
    LOp (.seq p q) (fun ws => G (F ws)) P (fun N => T₁ N + T₂ (L₁ N)) (fun N => L₂ (L₁ N)) := by
  refine ⟨fun ws R hP => ?_, fun ws R hP => ?_, fun x y h => Nat.add_le_add (h₁.mT h) (h₂.mT (h₁.mL h)),
    fun x y h => h₂.mL (h₁.mL h)⟩
  · obtain ⟨t₁, ht₁, r₁⟩ := h₁.go ws R hP
    obtain ⟨t₂, ht₂, r₂⟩ := h₂.go (F ws) R (hPQ ws hP)
    exact ⟨_, Nat.add_le_add ht₁ (ht₂.trans (h₂.mT (h₁.len ws R hP))), Run.seq r₁ r₂⟩
  · exact (h₂.len _ R (hPQ ws hP)).trans (h₂.mL (h₁.len ws R hP))

theorem LOp.weaken {p : BP 8} {F : List ℕ → List ℕ} {P P' : List ℕ → Prop} {T L : ℕ → ℕ}
    (h : LOp p F P T L) (hP : ∀ ws, P' ws → P ws) : LOp p F P' T L :=
  ⟨fun ws R h' => h.go ws R (hP ws h'), fun ws R h' => h.len ws R (hP ws h'), h.mT, h.mL⟩

theorem encs_cons (x : ℕ) (ws : List ℕ) : encs (x :: ws) = encodeNat x ++ encs ws := by simp [encs]

/-- A binary operation on the top two numbers. -/
def bin (op : ℕ → ℕ → ℕ) : List ℕ → List ℕ
  | x :: y :: r => op x y :: r
  | ws => ws

theorem LOp.ofBin {p : BP 8} {op : ℕ → ℕ → ℕ} {T L : ℕ → ℕ}
    (h : Impl p E2N encodeNat (fun q : ℕ × ℕ => op q.1 q.2) T L) :
    LOp p (bin op) (fun ws => 2 ≤ ws.length) T L := by
  refine ⟨fun ws R hl => ?_, fun ws R hl => ?_, h.mT, h.mL⟩
  all_goals
    match ws, hl with
    | x :: y :: r, _ =>
      have e1 : encs (x :: y :: r) ++ R = E2N (x, y) ++ (encs r ++ R) := by simp [encs, E2N]
      have e2 : encs (bin op (x :: y :: r)) ++ R = encodeNat (op x y) ++ (encs r ++ R) := by simp [encs, bin]
      first
        | (rw [e1, e2]; exact h.go (x, y) (encs r ++ R))
        | (rw [e1, e2]; exact h.len (x, y) (encs r ++ R))

def dupF : List ℕ → List ℕ
  | x :: r => x :: x :: r
  | ws => ws

theorem dupL : LOp (lift6 TMC.Stack.dupP) dupF (fun ws => 1 ≤ ws.length)
    (fun N => (4 * N + 16) + (4 * (2 * N + 0) + 4)) (fun N => 2 * N + 0) := by
  refine ⟨fun ws R hl => ?_, fun ws R hl => ?_, dupImpl.mT, dupImpl.mL⟩
  all_goals
    match ws, hl with
    | x :: r, _ =>
      have e1 : encs (x :: r) ++ R = encodeNat x ++ (encs r ++ R) := by simp [encs]
      have e2 : encs (dupF (x :: r)) ++ R = E2N (x, x) ++ (encs r ++ R) := by simp [encs, dupF, E2N]
      first
        | (rw [e1, e2]; exact dupImpl.go x (encs r ++ R))
        | (rw [e1, e2]; exact dupImpl.len x (encs r ++ R))

def swapF : List ℕ → List ℕ
  | x :: y :: r => y :: x :: r
  | ws => ws

theorem swapL : LOp (lift6 TMC.Stack.swapP) swapF (fun ws => 2 ≤ ws.length)
    (fun N => (4 * N + 20) + (4 * (1 * N + 0) + 4)) (fun N => 1 * N + 0) := by
  refine ⟨fun ws R hl => ?_, fun ws R hl => ?_, swapImpl.mT, swapImpl.mL⟩
  all_goals
    match ws, hl with
    | x :: y :: r, _ =>
      have e1 : encs (x :: y :: r) ++ R = E2N (x, y) ++ (encs r ++ R) := by simp [encs, E2N]
      have e2 : encs (swapF (x :: y :: r)) ++ R = E2N (y, x) ++ (encs r ++ R) := by simp [encs, swapF, E2N]
      first
        | (rw [e1, e2]; exact swapImpl.go (x, y) (encs r ++ R))
        | (rw [e1, e2]; exact swapImpl.len (x, y) (encs r ++ R))

theorem pushL (k : ℕ) : LOp (pushI k) (fun ws => k :: ws) (fun _ => True)
    (fun _ => 1) (fun N => 1 * N + (encodeNat k).length) := by
  refine ⟨fun ws R _ => ?_, fun ws R _ => ?_, (pushImpl k).mT, (pushImpl k).mL⟩
  · have := (pushImpl k).go () (encs ws ++ R); simpa [encs] using this
  · have := (pushImpl k).len () (encs ws ++ R); simpa [encs] using this

/-- Bring the number below the top `j` numbers to the top. -/
def rollF (j : ℕ) (ws : List ℕ) : List ℕ := ws.getD j 0 :: (ws.take j ++ ws.drop (j + 1))

def rollI (j : ℕ) : BP 8 :=
  .seq (moveN (0 : Fin 8) 3 2 j) (.seq (moveNat (0 : Fin 8) 4 2)
    (.seq (moveN (3 : Fin 8) 0 2 j) (moveNat (4 : Fin 8) 0 2)))

theorem encs_len_take_drop (ws : List ℕ) (j : ℕ) (hj : j < ws.length) :
    encs ws = encs (ws.take j) ++ (encodeNat (ws.getD j 0) ++ encs (ws.drop (j + 1))) := by
  have e : ws.drop j = ws[j] :: ws.drop (j + 1) := List.drop_eq_getElem_cons hj
  have e2 : ws.getD j 0 = ws[j] := by simp [List.getD, hj]
  rw [e2]
  calc encs ws = encs (ws.take j ++ ws.drop j) := by rw [List.take_append_drop]
    _ = _ := by rw [e]; simp only [encs, List.flatMap_append, List.flatMap_cons, List.append_assoc]

theorem rollL (j : ℕ) : LOp (rollI j) (rollF j) (fun ws => j < ws.length)
    (fun N => 4 * N + 16 * j + 20) (fun N => 1 * N + 0) := by
  refine ⟨fun ws R hj => ?_, fun ws R hj => ?_, fun x y h => by show 4 * x + 16 * j + 20 ≤ 4 * y + 16 * j + 20; omega, TimedNum.monoLin 1 0⟩
  · set xs := ws.take j
    set x := ws.getD j 0
    set ys := ws.drop (j + 1)
    have hxs : xs.length = j := by simp [xs]; omega
    have hX : encs ws ++ R = encs xs ++ (encodeNat x ++ (encs ys ++ R)) := by
      rw [encs_len_take_drop ws j hj]; simp only [List.append_assoc]; rfl
    have h1 := moveN_run (0 : Fin 8) 3 2 (by decide) (by decide) (by decide) xs
      (encodeNat x ++ (encs ys ++ R)) none (S0 (encs ws ++ R)) (by rw [hX]; rfl)
    set S1 := Function.update (Function.update (S0 (encs ws ++ R)) 0 (encodeNat x ++ (encs ys ++ R))) 3
      (encs xs.reverse ++ S0 (encs ws ++ R) 3)
    have h2 := moveNat_run (0 : Fin 8) 4 2 (by decide) (by decide) (by decide) x (encs ys ++ R) none S1
      (by simp [S1])
    set S2 := Function.update (Function.update S1 0 (encs ys ++ R)) 4 (encodeNat x ++ S1 4)
    have h3 := moveN_run (3 : Fin 8) 0 2 (by decide) (by decide) (by decide) xs.reverse [] none S2
      (by simp [S2, S1, S0, TMC.Mul.mk8])
    set S3 := Function.update (Function.update S2 3 []) 0 (encs xs.reverse.reverse ++ S2 0)
    have h4 := moveNat_run (4 : Fin 8) 0 2 (by decide) (by decide) (by decide) x [] none S3
      (by simp [S3, S2, S1, S0, TMC.Mul.mk8])
    have hfin : Function.update (Function.update S3 4 []) 0 (encodeNat x ++ S3 0) =
        S0 (encs (rollF j ws) ++ R) := by
      funext k; fin_cases k <;>
        simp [S3, S2, S1, S0, TMC.Mul.mk8, rollF, Function.update_apply, encs, x, xs, ys]
    rw [hfin] at h4
    rw [List.length_reverse, hxs] at h3
    rw [hxs] at h1
    refine ⟨_, ?_, Run.seq h1 (Run.seq h2 (Run.seq h3 h4))⟩
    have m1 := TMC.Fold.move_time xs
    have m3 := TMC.Fold.move_time xs.reverse
    rw [TMC.Fold.encs_reverse_len, List.length_reverse] at m3
    have hx := TMC.Impl.len_enc x
    have hN : (encs ws ++ R).length = (encs xs).length + (encodeNat x).length + (encs ys).length + R.length := by
      rw [hX]; simp; omega
    rw [hxs] at m1 m3
    omega
  · have hX : encs (rollF j ws) ++ R = encodeNat (ws.getD j 0) ++ (encs (ws.take j) ++ (encs (ws.drop (j+1)) ++ R)) := by
      simp [rollF, encs]
    have hY : encs ws ++ R = encs (ws.take j) ++ (encodeNat (ws.getD j 0) ++ (encs (ws.drop (j + 1)) ++ R)) := by
      rw [encs_len_take_drop ws j hj]; simp only [List.append_assoc]
    rw [hX, hY]; simp; omega

/-- Put the top number below the next `j` numbers. -/
def buryF (j : ℕ) : List ℕ → List ℕ
  | x :: ws => ws.take j ++ x :: ws.drop j
  | [] => []

def buryI (j : ℕ) : BP 8 :=
  .seq (moveNat (0 : Fin 8) 4 2) (.seq (moveN (0 : Fin 8) 3 2 j)
    (.seq (moveNat (4 : Fin 8) 0 2) (moveN (3 : Fin 8) 0 2 j)))

theorem buryL (j : ℕ) : LOp (buryI j) (buryF j) (fun ws => j < ws.length)
    (fun N => 4 * N + 16 * j + 20) (fun N => 1 * N + 0) := by
  refine ⟨fun ws R hj => ?_, fun ws R hj => ?_, fun x y h => by show 4 * x + 16 * j + 20 ≤ 4 * y + 16 * j + 20; omega,
    TimedNum.monoLin 1 0⟩
  · match ws, hj with
    | x :: ws, hj =>
    simp only [List.length_cons] at hj
    set xs := ws.take j
    set ys := ws.drop j
    have hxs : xs.length = j := by simp [xs]; omega
    have hW : encs ws = encs xs ++ encs ys := by
      simp only [encs, xs, ys]; rw [← List.flatMap_append, List.take_append_drop]
    have h1 := moveNat_run (0 : Fin 8) 4 2 (by decide) (by decide) (by decide) x (encs ws ++ R) none
      (S0 (encs (x :: ws) ++ R)) (by simp [S0, TMC.Mul.mk8, encs])
    set S1 := Function.update (Function.update (S0 (encs (x :: ws) ++ R)) 0 (encs ws ++ R)) 4
      (encodeNat x ++ S0 (encs (x :: ws) ++ R) 4)
    have h2 := moveN_run (0 : Fin 8) 3 2 (by decide) (by decide) (by decide) xs (encs ys ++ R) none S1
      (by simp [S1, hW])
    set S2 := Function.update (Function.update S1 0 (encs ys ++ R)) 3 (encs xs.reverse ++ S1 3)
    have h3 := moveNat_run (4 : Fin 8) 0 2 (by decide) (by decide) (by decide) x [] none S2
      (by simp [S2, S1, S0, TMC.Mul.mk8])
    set S3 := Function.update (Function.update S2 4 []) 0 (encodeNat x ++ S2 0)
    have h4 := moveN_run (3 : Fin 8) 0 2 (by decide) (by decide) (by decide) xs.reverse [] none S3
      (by simp [S3, S2, S1, S0, TMC.Mul.mk8])
    have hfin : Function.update (Function.update S3 3 []) 0 (encs xs.reverse.reverse ++ S3 0) =
        S0 (encs (buryF j (x :: ws)) ++ R) := by
      funext k; fin_cases k <;> simp [S3, S2, S1, S0, TMC.Mul.mk8, buryF, encs, xs, ys]
    rw [hfin] at h4
    rw [List.length_reverse, hxs] at h4
    rw [hxs] at h2
    refine ⟨_, ?_, Run.seq h1 (Run.seq h2 (Run.seq h3 h4))⟩
    have m1 := TMC.Fold.move_time xs
    have m3 := TMC.Fold.move_time xs.reverse
    rw [TMC.Fold.encs_reverse_len, List.length_reverse] at m3
    have hx := TMC.Impl.len_enc x
    have hN : (encs (x :: ws) ++ R).length = (encodeNat x).length + (encs xs).length + (encs ys).length + R.length := by
      simp [encs_cons, hW]; omega
    rw [hxs] at m1 m3
    omega
  · match ws, hj with
    | x :: ws, hj =>
    have : encs ws = encs (ws.take j) ++ encs (ws.drop j) := by
      simp only [encs]; rw [← List.flatMap_append, List.take_append_drop]
    have e : encs (buryF j (x :: ws)) ++ R = encs (ws.take j) ++ (encodeNat x ++ (encs (ws.drop j) ++ R)) := by
      simp [buryF, encs]
    have e2 : encs (x :: ws) ++ R = encodeNat x ++ (encs (ws.take j) ++ (encs (ws.drop j) ++ R)) := by
      rw [encs_cons, this]; simp
    rw [e, e2]; simp; omega

theorem rollF_app (A B : List ℕ) (x : ℕ) : rollF A.length (A ++ x :: B) = x :: (A ++ B) := by
  simp [rollF]

theorem buryF_app (A B : List ℕ) (x : ℕ) : buryF A.length (x :: (A ++ B)) = A ++ x :: B := by
  simp [buryF]

end TMC.StackOps
