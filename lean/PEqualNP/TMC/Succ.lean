import PEqualNP.TMC.NumKit

/-! # Succinct tableau: encoding layer -/

namespace TMC.Succ

/-- `s` as `b` bits, least significant first. -/
def tb : ℕ → ℕ → List Bool
  | _, 0 => []
  | s, b + 1 => (s % 2 == 1) :: tb (s / 2) b

/-- read `b` bits (least significant first) from a bit function. -/
def dv (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | b + 1 => 2 * dv (fun m => f (m + 1)) b + (if f 0 then 1 else 0)

theorem dv_congr : ∀ (b : ℕ) (f f' : ℕ → Bool), (∀ o < b, f o = f' o) → dv f b = dv f' b
  | 0, _, _, _ => rfl
  | b + 1, f, f', h => by
      simp only [dv]
      rw [dv_congr b (fun m => f (m + 1)) (fun m => f' (m + 1)) (fun o ho => h (o + 1) (by omega)),
        h 0 (by omega)]

theorem dv_tb : ∀ (b s : ℕ), dv (fun o => (tb s b).getD o false) b = s % 2 ^ b
  | 0, s => by simp [dv, Nat.mod_one]
  | b + 1, s => by
      simp only [dv, tb]
      have ih := dv_tb b (s / 2)
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      rw [ih]
      have h2 : s % 2 < 2 := Nat.mod_lt _ (by norm_num)
      have : (if (s % 2 == 1) = true then 1 else 0) = s % 2 := by
        rcases Nat.mod_two_eq_zero_or_one s with h | h <;> simp [h]
      rw [this, pow_succ, mul_comm (2 ^ b) 2, Nat.mod_mul]
      omega

theorem length_tb : ∀ b s, (tb s b).length = b
  | 0, _ => rfl
  | b + 1, s => by simp [tb, length_tb b]

theorem tb_getD_ge (s b o : ℕ) (h : b ≤ o) : (tb s b).getD o false = false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [length_tb]; exact h)]; rfl

theorem dv_tb_eq {b s : ℕ} (hs : s < 2 ^ b) : dv (fun o => (tb s b).getD o false) b = s := by
  rw [dv_tb, Nat.mod_eq_of_lt hs]

theorem lt_two_pow_self' (s : ℕ) : s < 2 ^ s := Nat.lt_two_pow_self

theorem bits_len_le_iff (m N : ℕ) : (Nat.bits m).length ≤ N ↔ m < 2 ^ N := by
  rw [Nat.size_eq_bits_len]; exact Nat.size_le

theorem nu_idx (I : List Bool) (m : ℕ) (h : m < 2 ^ I.length) :
    TMC.Pad.nu (TMC.Pad.padTo I (Nat.bits m)) = m :=
  TMC.Pad.nu_padTo_bits I m ((bits_len_le_iff _ _).2 h)

section layout
variable (k q g : ℕ)

/-- one tableau cell: witness bits first, then blocks of `B = (q+2) + k (g+3)` bits per step. -/
def cell (w : List Bool) (st : ℕ → Fin (q + 2)) (wr : Fin k → ℕ → Fin (g + 3)) (n m : ℕ) : Bool :=
  if m < 2 ^ n then w.getD m false else
  if (m - 2 ^ n) % (q + 2 + k * (g + 3)) < q + 2 then
    (tb (st ((m - 2 ^ n) / (q + 2 + k * (g + 3)))).val (q + 2)).getD ((m - 2 ^ n) % (q + 2 + k * (g + 3))) false
  else if h : ((m - 2 ^ n) % (q + 2 + k * (g + 3)) - (q + 2)) / (g + 3) < k then
    (tb (wr ⟨_, h⟩ ((m - 2 ^ n) / (q + 2 + k * (g + 3)))).val (g + 3)).getD
      (((m - 2 ^ n) % (q + 2 + k * (g + 3)) - (q + 2)) % (g + 3)) false
  else false

theorem cell_st (w st wr) (n t o : ℕ) (ho : o < q + 2) :
    cell k q g w st wr n (2 ^ n + t * (q + 2 + k * (g + 3)) + o) = (tb (st t).val (q + 2)).getD o false := by
  have hB : 0 < q + 2 + k * (g + 3) := by omega
  have e : 2 ^ n + t * (q + 2 + k * (g + 3)) + o - 2 ^ n = o + (q + 2 + k * (g + 3)) * t := by ring_nf; omega
  have hm : o % (q + 2 + k * (g + 3)) = o := Nat.mod_eq_of_lt (by omega)
  have hd : o / (q + 2 + k * (g + 3)) = 0 := Nat.div_eq_of_lt (by omega)
  simp only [cell, e, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hB, hm, hd, zero_add, ho, if_true]
  rw [if_neg (by omega)]

theorem cell_wr (w st wr) (n t : ℕ) (j : Fin k) (o : ℕ) (ho : o < g + 3) :
    cell k q g w st wr n (2 ^ n + t * (q + 2 + k * (g + 3)) + (q + 2 + (j.val * (g + 3) + o))) =
      (tb (wr j t).val (g + 3)).getD o false := by
  have hB : 0 < q + 2 + k * (g + 3) := by omega
  have hjk : j.val * (g + 3) + o < k * (g + 3) := by
    have := j.isLt
    calc j.val * (g + 3) + o < j.val * (g + 3) + (g + 3) := by omega
      _ = (j.val + 1) * (g + 3) := by ring
      _ ≤ k * (g + 3) := Nat.mul_le_mul_right _ this
  have e : 2 ^ n + t * (q + 2 + k * (g + 3)) + (q + 2 + (j.val * (g + 3) + o)) - 2 ^ n =
      (q + 2 + (j.val * (g + 3) + o)) + (q + 2 + k * (g + 3)) * t := by ring_nf; omega
  have hm : (q + 2 + (j.val * (g + 3) + o)) % (q + 2 + k * (g + 3)) = q + 2 + (j.val * (g + 3) + o) :=
    Nat.mod_eq_of_lt (by omega)
  have hd : (q + 2 + (j.val * (g + 3) + o)) / (q + 2 + k * (g + 3)) = 0 := Nat.div_eq_of_lt (by omega)
  have hj : (j.val * (g + 3) + o) / (g + 3) = j.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ho, zero_add]
  have ho' : (j.val * (g + 3) + o) % (g + 3) = o := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ho]
  have hsub : q + 2 + (j.val * (g + 3) + o) - (q + 2) = j.val * (g + 3) + o := by omega
  simp only [cell, e, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hB, hm, hd, zero_add, hsub]
  rw [if_neg (by omega), if_neg (by omega), dif_pos (by rw [hj]; exact j.isLt)]
  simp only [hj, ho']

theorem cell_w (w st wr) (n m : ℕ) (hm : m < 2 ^ n) : cell k q g w st wr n m = w.getD m false := by
  simp [cell, hm]

end layout

section main
variable (k q g c : ℕ) (δ : Fin (q + 2) → (Fin k → Fin (g + 3)) → Fin (q + 2) × (Fin k → Fin (g + 3)))
  (P Q : ℕ × ℕ × ℕ → ℕ)

def TT (n : ℕ) : ℕ := 2 ^ n * (n + 1) ^ c + c

def aR : ℕ := 2 * (q + 2) + 2 * (k * (g + 3)) + 1

/-- tableau address of read `l` at step `t`. -/
def addr (l n t : ℕ) : ℕ :=
  if l < q + 2 then 2 ^ n + t * (q + 2 + k * (g + 3)) + l
  else if l < 2 * (q + 2) then 2 ^ n + (t + 1) * (q + 2 + k * (g + 3)) + (l - (q + 2))
  else if l < 2 * (q + 2) + k * (g + 3) then
    2 ^ n + t * (q + 2 + k * (g + 3)) + (q + 2 + (l - 2 * (q + 2)))
  else if l < 2 * (q + 2) + 2 * (k * (g + 3)) then
    2 ^ n + (Q ((l - 2 * (q + 2) - k * (g + 3)) / (g + 3), n, t) - 1) * (q + 2 + k * (g + 3)) +
      (q + 2 + (l - 2 * (q + 2) - k * (g + 3)))
  else P (0, n, t) - n

def stD (R : ℕ → Bool) (off : ℕ) : Fin (q + 2) :=
  ⟨dv (fun o => R (off + o)) (q + 2) % (q + 2), Nat.mod_lt _ (by omega)⟩

def wrD (R : ℕ → Bool) (off : ℕ) : Fin (g + 3) :=
  ⟨dv (fun o => R (off + o)) (g + 3) % (g + 3), Nat.mod_lt _ (by omega)⟩

def symOf (R : ℕ → Bool) (qz : ℕ → Bool) (pltn plt inb : Bool) (j : Fin k) : Fin (g + 3) :=
  if qz j.val = true then
    (if j.val = 0 ∧ plt = true then (if (if pltn = true then inb else R (aR k q g - 1)) = true then 2 else 1) else 0)
  else wrD g R (2 * (q + 2) + k * (g + 3) + j.val * (g + 3))

def core (R : ℕ → Bool) (gt eqT z0 : Bool) (qz : ℕ → Bool) (pltn plt inb : Bool) : Bool :=
  if gt = true then true else if eqT = true then decide (stD q R 0 = 1) else
  decide ((z0 = true → stD q R 0 = 0) ∧
    stD q R (q + 2) = (δ (stD q R 0) (symOf k q g R qz pltn plt inb)).1 ∧
    ∀ j : Fin k, wrD g R (2 * (q + 2) + j.val * (g + 3)) = (δ (stD q R 0) (symOf k q g R qz pltn plt inb)).2 j)

/-- the checker, as a function. -/
def chkM (p : List Bool × List Bool) : Bool :=
  core k q g δ (fun l => p.2.getD l false)
    (decide (TT c p.1.length < TMC.Pad.nu (p.2.drop (aR k q g))))
    (decide (TMC.Pad.nu (p.2.drop (aR k q g)) = TT c p.1.length))
    (decide (TMC.Pad.nu (p.2.drop (aR k q g)) = 0))
    (fun j => decide (Q (j, p.1.length, TMC.Pad.nu (p.2.drop (aR k q g))) = 0))
    (decide (P (0, p.1.length, TMC.Pad.nu (p.2.drop (aR k q g))) < p.1.length))
    (decide (P (0, p.1.length, TMC.Pad.nu (p.2.drop (aR k q g))) < p.1.length + 2 ^ p.1.length))
    (p.1.getD (P (0, p.1.length, TMC.Pad.nu (p.2.drop (aR k q g)))) false)

theorem room (B : ℕ) (hB : 1 ≤ B) (n : ℕ) :
    2 ^ n + (TT c n + 1) * B ≤ 2 ^ (n + (2 * c + B + 1) * (Nat.log 2 (n + 2) + 1)) := by
  have hL : n + 2 < 2 ^ (Nat.log 2 (n + 2) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hpow : ∀ e, (n + 2) ^ e ≤ 2 ^ (e * (Nat.log 2 (n + 2) + 1)) := fun e => by
    rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left hL.le e
  have h2 : ∀ e, 2 ^ e ≤ (n + 2) ^ e := fun e => Nat.pow_le_pow_left (by omega) e
  set A := 2 ^ n with hA
  set X := (n + 2) ^ c with hX
  have hA1 : 1 ≤ A := Nat.one_le_two_pow
  have hX1 : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
  have hX2 : (n + 1) ^ c ≤ X := Nat.pow_le_pow_left (by omega) c
  have hc : c + 2 ≤ (n + 2) ^ (c + 1) := le_trans (Nat.lt_two_pow_self (n := c + 1)) (h2 _)
  have hBb : B + 1 ≤ (n + 2) ^ B := le_trans (Nat.lt_two_pow_self (n := B)) (h2 _)
  have hZ : X + c + 1 ≤ X * (c + 2) := by nlinarith
  have step1 : A + (TT c n + 1) * B ≤ A * (X * (c + 2)) * (B + 1) := by
    have : TT c n + 1 ≤ A * (X + c + 1) := by
      simp only [TT]; rw [← hA]; nlinarith [Nat.mul_le_mul_left A hX2]
    have h3 : A * (X + c + 1) ≤ A * (X * (c + 2)) := Nat.mul_le_mul_left _ hZ
    have h4 : 1 ≤ X * (c + 2) := by nlinarith
    nlinarith [Nat.mul_le_mul_right B (le_trans this h3)]
  have step2 : X * (c + 2) * (B + 1) ≤ (n + 2) ^ (2 * c + B + 1) := by
    have : (n + 2) ^ (2 * c + B + 1) = X * (n + 2) ^ (c + 1) * (n + 2) ^ B := by
      rw [hX, ← pow_add, ← pow_add]; congr 1; ring
    rw [this]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hc) hBb
  calc A + (TT c n + 1) * B ≤ A * (X * (c + 2)) * (B + 1) := step1
    _ = A * (X * (c + 2) * (B + 1)) := by ring
    _ ≤ A * (n + 2) ^ (2 * c + B + 1) := Nat.mul_le_mul_left _ step2
    _ ≤ A * 2 ^ ((2 * c + B + 1) * (Nat.log 2 (n + 2) + 1)) := Nat.mul_le_mul_left _ (hpow _)
    _ = 2 ^ (n + (2 * c + B + 1) * (Nat.log 2 (n + 2) + 1)) := by rw [hA, ← pow_add]

theorem jlt {k g : ℕ} (j : Fin k) (o : ℕ) (ho : o < g + 3) : j.val * (g + 3) + o < k * (g + 3) := by
  have := j.isLt
  calc j.val * (g + 3) + o < j.val * (g + 3) + (g + 3) := by omega
    _ = (j.val + 1) * (g + 3) := by ring
    _ ≤ k * (g + 3) := Nat.mul_le_mul_right _ this

theorem addr_st (n t o : ℕ) (ho : o < q + 2) :
    addr k q g P Q o n t = 2 ^ n + t * (q + 2 + k * (g + 3)) + o := by
  simp [addr, ho]

theorem addr_st1 (n t o : ℕ) (ho : o < q + 2) :
    addr k q g P Q (q + 2 + o) n t = 2 ^ n + (t + 1) * (q + 2 + k * (g + 3)) + o := by
  simp only [addr]; rw [if_neg (by omega), if_pos (by omega)]; congr 1; omega

theorem addr_wr (n t : ℕ) (j : Fin k) (o : ℕ) (ho : o < g + 3) :
    addr k q g P Q (2 * (q + 2) + (j.val * (g + 3) + o)) n t =
      2 ^ n + t * (q + 2 + k * (g + 3)) + (q + 2 + (j.val * (g + 3) + o)) := by
  have := jlt j o ho
  simp only [addr]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; congr 2; omega

theorem addr_wq (n t : ℕ) (j : Fin k) (o : ℕ) (ho : o < g + 3) :
    addr k q g P Q (2 * (q + 2) + k * (g + 3) + (j.val * (g + 3) + o)) n t =
      2 ^ n + (Q (j.val, n, t) - 1) * (q + 2 + k * (g + 3)) + (q + 2 + (j.val * (g + 3) + o)) := by
  have := jlt j o ho
  have hj : (j.val * (g + 3) + o) / (g + 3) = j.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ho, zero_add]
  have e : 2 * (q + 2) + k * (g + 3) + (j.val * (g + 3) + o) - 2 * (q + 2) - k * (g + 3) = j.val * (g + 3) + o := by
    omega
  simp only [addr]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), e, hj]

theorem addr_w (n t : ℕ) : addr k q g P Q (aR k q g - 1) n t = P (0, n, t) - n := by
  have e : aR k q g - 1 = 2 * (q + 2) + 2 * (k * (g + 3)) := by simp [aR]
  rw [e]; simp only [addr]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem stD_eq (R : ℕ → Bool) (off : ℕ) (s : Fin (q + 2))
    (h : ∀ o < q + 2, R (off + o) = (tb s.val (q + 2)).getD o false) : stD q R off = s := by
  apply Fin.ext
  simp only [stD]
  rw [dv_congr _ _ _ h, dv_tb_eq (lt_trans s.isLt Nat.lt_two_pow_self), Nat.mod_eq_of_lt s.isLt]

theorem wrD_eq (R : ℕ → Bool) (off : ℕ) (s : Fin (g + 3))
    (h : ∀ o < g + 3, R (off + o) = (tb s.val (g + 3)).getD o false) : wrD g R off = s := by
  apply Fin.ext
  simp only [wrD]
  rw [dv_congr _ _ _ h, dv_tb_eq (lt_trans s.isLt Nat.lt_two_pow_self), Nat.mod_eq_of_lt s.isLt]

theorem stD_congr (R R' : ℕ → Bool) (off off' : ℕ) (h : ∀ o < q + 2, R (off + o) = R' (off' + o)) :
    stD q R off = stD q R' off' := by
  apply Fin.ext; simp only [stD]; rw [dv_congr _ _ _ h]

theorem wrD_congr (R R' : ℕ → Bool) (off off' : ℕ) (h : ∀ o < g + 3, R (off + o) = R' (off' + o)) :
    wrD g R off = wrD g R' off' := by
  apply Fin.ext; simp only [wrD]; rw [dv_congr _ _ _ h]

theorem nu_lt : ∀ l : List Bool, TMC.Pad.nu l < 2 ^ l.length
  | [] => by simp [TMC.Pad.nu]
  | b :: r => by
      have := nu_lt r
      simp only [TMC.Pad.nu, List.foldr_cons, List.length_cons, pow_succ] at this ⊢
      split <;> omega

/-- the statement's symbol function. -/
def symS (x w : List Bool) (wr : Fin k → ℕ → Fin (g + 3)) (t : ℕ) (j : Fin k) : Fin (g + 3) :=
  if Q (j, x.length, t) = 0 then
    (if j.val = 0 ∧ P (j, x.length, t) < x.length + 2 ^ x.length then
      (if (x ++ w).getD (P (j, x.length, t)) false = true then 2 else 1) else 0)
  else wr j (Q (j, x.length, t) - 1)

def RunP (x w : List Bool) (st : ℕ → Fin (q + 2)) (wr : Fin k → ℕ → Fin (g + 3)) : Prop :=
  st 0 = 0 ∧ st (TT c x.length) = 1 ∧ ∀ t < TT c x.length,
    st (t + 1) = (δ (st t) (symS k g P Q x w wr t)).1 ∧ ∀ j, wr j t = (δ (st t) (symS k g P Q x w wr t)).2 j

/-- the reads of `chk` for index `i`. -/
def rd (tab x i : List Bool) : List Bool :=
  (List.range (aR k q g)).map (fun l =>
    tab.getD (TMC.Pad.nu (TMC.Pad.padTo i (Nat.bits (addr k q g P Q l x.length (TMC.Pad.nu i))))) false)

theorem rd_getD (tab x i : List Bool) (l : ℕ) (hl : l < aR k q g) :
    (rd k q g P Q tab x i ++ i).getD l false =
      tab.getD (TMC.Pad.nu (TMC.Pad.padTo i (Nat.bits (addr k q g P Q l x.length (TMC.Pad.nu i))))) false := by
  rw [List.getD_append _ _ _ _ (by simp [rd, hl])]
  simp [rd, List.getD_eq_getElem?_getD, hl]

theorem rd_drop (tab x i : List Bool) : (rd k q g P Q tab x i ++ i).drop (aR k q g) = i := by
  rw [List.drop_append_of_le_length (by simp [rd])]; simp [rd]

theorem rd_in (tab x i : List Bool) (l : ℕ) (hl : l < aR k q g)
    (ha : addr k q g P Q l x.length (TMC.Pad.nu i) < 2 ^ i.length) :
    (rd k q g P Q tab x i ++ i).getD l false = tab.getD (addr k q g P Q l x.length (TMC.Pad.nu i)) false := by
  rw [rd_getD k q g P Q tab x i l hl, nu_idx _ _ ha]

theorem tab_getD (w : List Bool) (st wr) (n N m : ℕ) (hm : m < 2 ^ N) :
    ((List.range (2 ^ N)).map (cell k q g w st wr n)).getD m false = cell k q g w st wr n m := by
  simp [List.getD_eq_getElem?_getD, hm]

/-- **(→)**: an accepting run gives a tableau that `chk` accepts at every index. -/
theorem fwd (x w : List Bool) (hw : w.length = 2 ^ x.length) (st : ℕ → Fin (q + 2))
    (wr : Fin k → ℕ → Fin (g + 3)) (hrun : RunP k q g c δ P Q x w st wr)
    (hQ : ∀ (j : ℕ) t, Q (j, x.length, t) ≤ t) (i : List Bool)
    (hN : 2 ^ x.length + (TT c x.length + 1) * (q + 2 + k * (g + 3)) ≤ 2 ^ i.length) :
    chkM k q g c δ P Q
      (x, rd k q g P Q ((List.range (2 ^ i.length)).map (cell k q g w st wr x.length)) x i ++ i) = true := by
  obtain ⟨h0, hT, hstep⟩ := hrun
  set n := x.length with hn
  set B := q + 2 + k * (g + 3) with hB
  set tab := (List.range (2 ^ i.length)).map (cell k q g w st wr n) with htab
  set t := TMC.Pad.nu i with ht
  have hRc : ∀ l < aR k q g, addr k q g P Q l n t < 2 ^ i.length →
      (rd k q g P Q tab x i ++ i).getD l false = cell k q g w st wr n (addr k q g P Q l n t) := by
    intro l hl ha; rw [rd_in k q g P Q tab x i l hl ha, htab, tab_getD _ _ _ _ _ _ _ _ _ ha]
  have hrange : ∀ s ≤ TT c n, ∀ o < B, 2 ^ n + s * B + o < 2 ^ i.length := by
    intro s hs o ho
    have h1 : (s + 1) * B ≤ (TT c n + 1) * B := Nat.mul_le_mul_right _ (by omega)
    have h2 : s * B + o < (s + 1) * B := by rw [add_mul]; omega
    omega
  have haR : aR k q g = 2 * (q + 2) + 2 * (k * (g + 3)) + 1 := rfl
  set R := fun l => (rd k q g P Q tab x i ++ i).getD l false with hR
  have hstAt : ∀ s ≤ TT c n, ∀ off, (∀ o < q + 2, addr k q g P Q (off + o) n t = 2 ^ n + s * B + o) →
      off + (q + 2) ≤ aR k q g → stD q R off = st s := by
    intro s hs off hoff hle
    apply stD_eq
    intro o ho
    have ha := hoff o ho
    simp only [hR]
    rw [hRc _ (by omega) (by rw [ha]; exact hrange s hs o (by omega)), ha, cell_st k q g w st wr n s o ho]
  unfold chkM
  simp only [rd_drop]
  rw [← ht, ← hR, ← hn]
  by_cases hgt : TT c n < t
  · simp [core, hgt]
  have hst0 : stD q R 0 = st t :=
    hstAt t (by omega) 0 (fun o ho => by rw [zero_add, addr_st k q g P Q n t o ho]) (by omega)
  by_cases heq : t = TT c n
  · have h1 : stD q R 0 = 1 := by rw [hst0, heq, hT]
    simp [core, hgt, heq, h1]
  have hlt : t < TT c n := by omega
  have hst1 : stD q R (q + 2) = st (t + 1) :=
    hstAt (t + 1) (by omega) (q + 2) (fun o ho => by rw [addr_st1 k q g P Q n t o ho]) (by omega)
  have hwrAt : ∀ (s : ℕ), s ≤ TT c n → ∀ (j : Fin k) (off : ℕ),
      (∀ o < g + 3, addr k q g P Q (off + o) n t = 2 ^ n + s * B + (q + 2 + (j.val * (g + 3) + o))) →
      off + (g + 3) ≤ aR k q g → wrD g R off = wr j s := by
    intro s hs j off hoff hle
    apply wrD_eq
    intro o ho
    have ha := hoff o ho
    have hj := jlt j o ho
    simp only [hR]
    rw [hRc _ (by omega) (by rw [ha]; exact hrange s hs _ (by omega)), ha, cell_wr k q g w st wr n s j o ho]
  have hwr : ∀ j : Fin k, wrD g R (2 * (q + 2) + j.val * (g + 3)) = wr j t := by
    intro j
    have := jlt (g := g) j (g + 2) (by omega)
    refine hwrAt t (by omega) j _ (fun o ho => ?_) (by omega)
    rw [Nat.add_assoc, addr_wr k q g P Q n t j o ho]
  have hsym : symOf k q g R (fun j => decide (Q (j, n, t) = 0)) (decide (P (0, n, t) < n))
      (decide (P (0, n, t) < n + 2 ^ n)) (x.getD (P (0, n, t)) false) = symS k g P Q x w wr t := by
    funext j
    unfold symOf symS
    rw [← hn]
    by_cases hq : Q (j.val, n, t) = 0
    · simp only [hq, decide_true, if_true, ← hn]
      by_cases hj0 : j.val = 0
      · simp only [hj0, true_and, decide_eq_true_eq]
        by_cases hp : P (0, n, t) < n + 2 ^ n
        · simp only [hp, if_true]
          by_cases hpn : P (0, n, t) < n
          · rw [List.getD_append _ _ _ _ hpn]; simp [hpn]
          · have hw1 : P (0, n, t) - n < 2 ^ n := by omega
            have hR1 : R (aR k q g - 1) = w.getD (P (0, n, t) - n) false := by
              simp only [hR]
              rw [hRc _ (by omega) (by rw [addr_w]; exact lt_of_lt_of_le hw1 (by omega)), addr_w,
                cell_w k q g w st wr n _ hw1]
            rw [List.getD_append_right _ _ _ _ (by omega)]
            simp [hpn, hR1, ← hn]
        · simp [hp]
      · simp [hj0]
    · simp only [hq, decide_false, Bool.false_eq_true, if_false]
      have := jlt (g := g) j (g + 2) (by omega)
      have hQt := hQ j.val t
      refine hwrAt (Q (j.val, n, t) - 1) (by have := hQ j.val t; omega) j (2 * (q + 2) + k * (g + 3) + j.val * (g + 3)) (fun o ho => ?_) (by simp only [haR]; omega)
      rw [Nat.add_assoc, addr_wq k q g P Q n t j o ho]
  obtain ⟨e1, e2⟩ := hstep t hlt
  simp only [core, hgt, heq, decide_false, if_false, hst0, hst1, hwr, hsym]
  simp only [Bool.false_eq_true, if_false, decide_eq_true_eq]
  exact ⟨fun hz => by rw [hz, h0], e1, e2⟩

theorem TT_pos (n : ℕ) : 0 < TT c n := by
  simp only [TT]; have := Nat.one_le_two_pow (n := n); have := Nat.one_le_pow c (n + 1) (by omega); nlinarith

/-- **(←)**: a tableau accepted at every index decodes to an accepting run. -/
theorem bwd (x tab : List Bool) (N : ℕ) (htab : tab.length = 2 ^ N)
    (hN : 2 ^ x.length + (TT c x.length + 1) * (q + 2 + k * (g + 3)) ≤ 2 ^ N)
    (hQ : ∀ (j : ℕ) t, Q (j, x.length, t) ≤ t)
    (hchk : ∀ i : List Bool, i.length = N → chkM k q g c δ P Q (x, rd k q g P Q tab x i ++ i) = true) :
    ∃ w : List Bool, w.length = 2 ^ x.length ∧ ∃ st wr, RunP k q g c δ P Q x w st wr := by
  set n := x.length with hn
  set B := q + 2 + k * (g + 3) with hB
  have haR : aR k q g = 2 * (q + 2) + 2 * (k * (g + 3)) + 1 := rfl
  set Rt : ℕ → Bool := fun m => tab.getD m false with hRt
  set w := tab.take (2 ^ n) with hw
  have h2n : 2 ^ n ≤ 2 ^ N := by
    have : 0 ≤ (TT c n + 1) * B := Nat.zero_le _
    omega
  have hwl : w.length = 2 ^ n := by simp [hw, htab, h2n]
  set st : ℕ → Fin (q + 2) := fun s => stD q Rt (2 ^ n + s * B) with hst
  set wr : Fin k → ℕ → Fin (g + 3) := fun j s => wrD g Rt (2 ^ n + s * B + (q + 2 + j.val * (g + 3))) with hwr
  have hrange : ∀ s ≤ TT c n, ∀ o < B, 2 ^ n + s * B + o < 2 ^ N := by
    intro s hs o ho
    have h1 : (s + 1) * B ≤ (TT c n + 1) * B := Nat.mul_le_mul_right _ (by omega)
    have h2 : s * B + o < (s + 1) * B := by rw [add_mul]; omega
    omega
  -- the check at step s
  have key : ∀ s ≤ TT c n, chkM k q g c δ P Q
      (x, rd k q g P Q tab x (TMC.Pad.padTo (List.replicate N false) (Nat.bits s)) ++
        TMC.Pad.padTo (List.replicate N false) (Nat.bits s)) = true := fun s _ =>
    hchk _ (by rw [TMC.Pad.length_padTo]; simp)
  have hnu : ∀ s ≤ TT c n, TMC.Pad.nu (TMC.Pad.padTo (List.replicate N false) (Nat.bits s)) = s := by
    intro s hs
    apply nu_idx
    simp only [List.length_replicate]
    have := hrange s hs 0 (by omega)
    have : s ≤ s * B := Nat.le_mul_of_pos_right s (by omega)
    have := Nat.one_le_two_pow (n := n)
    omega
  refine ⟨w, hwl, st, wr, ?_⟩
  -- decoding lemmas at step s
  have dec : ∀ s ≤ TT c n,
      let i := TMC.Pad.padTo (List.replicate N false) (Nat.bits s)
      let R := fun l => (rd k q g P Q tab x i ++ i).getD l false
      (∀ l < aR k q g, addr k q g P Q l n s < 2 ^ N → R l = Rt (addr k q g P Q l n s)) := by
    intro s hs i R l hl ha
    have hi : i.length = N := by simp [i, TMC.Pad.length_padTo]
    simp only [R]
    rw [rd_in k q g P Q tab x i l hl (by rw [hi, hnu s hs]; exact ha), hnu s hs]
  have step : ∀ s ≤ TT c n, (s = TT c n → st s = 1) ∧ (s < TT c n → (s = 0 → st s = 0) ∧
      st (s + 1) = (δ (st s) (symS k g P Q x w wr s)).1 ∧ ∀ j, wr j s = (δ (st s) (symS k g P Q x w wr s)).2 j) := by
    intro s hs
    have hk := key s hs
    have hR := dec s hs
    set i := TMC.Pad.padTo (List.replicate N false) (Nat.bits s) with hi
    set R := fun l => (rd k q g P Q tab x i ++ i).getD l false with hRdef
    have hR : ∀ l < aR k q g, addr k q g P Q l n s < 2 ^ N → R l = Rt (addr k q g P Q l n s) := hR
    unfold chkM at hk
    simp only [rd_drop] at hk
    rw [hnu s hs, ← hRdef, ← hn] at hk
    have hgt : ¬ TT c n < s := by omega
    have hst0 : stD q R 0 = st s := by
      refine stD_congr _ _ _ _ _ (fun o ho => ?_)
      rw [zero_add, hR o (by omega) (by rw [addr_st k q g P Q n s o ho]; exact hrange s hs o (by omega)),
        addr_st k q g P Q n s o ho]
    constructor
    · intro heq
      simp only [core, hgt, heq, decide_false, decide_true, Bool.false_eq_true, if_false, if_true,
        decide_eq_true_eq] at hk
      rw [← hst0]; simpa using hk
    intro hlt
    have hne : s ≠ TT c n := by omega
    have hst1 : stD q R (q + 2) = st (s + 1) := by
      refine stD_congr _ _ _ _ _ (fun o ho => ?_)
      rw [hR _ (by omega) (by rw [addr_st1 k q g P Q n s o ho]; exact hrange (s + 1) (by omega) o (by omega)),
        addr_st1 k q g P Q n s o ho]
    have hwrj : ∀ j : Fin k, wrD g R (2 * (q + 2) + j.val * (g + 3)) = wr j s := by
      intro j
      have := jlt (g := g) j (g + 2) (by omega)
      refine wrD_congr _ _ _ _ _ (fun o ho => ?_)
      have hj := jlt (g := g) j o ho
      rw [Nat.add_assoc, hR _ (by omega) (by rw [addr_wr k q g P Q n s j o ho]; exact hrange s hs _ (by omega)),
        addr_wr k q g P Q n s j o ho]
      congr 1; ring
    have hsym : symOf k q g R (fun j => decide (Q (j, n, s) = 0)) (decide (P (0, n, s) < n))
        (decide (P (0, n, s) < n + 2 ^ n)) (x.getD (P (0, n, s)) false) = symS k g P Q x w wr s := by
      funext j
      unfold symOf symS
      rw [← hn]
      by_cases hq : Q (j.val, n, s) = 0
      · simp only [hq, decide_true, if_true]
        by_cases hj0 : j.val = 0
        · simp only [hj0, true_and, decide_eq_true_eq]
          by_cases hp : P (0, n, s) < n + 2 ^ n
          · simp only [hp, if_true]
            by_cases hpn : P (0, n, s) < n
            · rw [List.getD_append _ _ _ _ hpn]; simp [hpn]
            · have hw1 : P (0, n, s) - n < 2 ^ n := by omega
              have hR1 : R (aR k q g - 1) = w.getD (P (0, n, s) - n) false := by
                rw [hR _ (by omega) (by rw [addr_w]; exact lt_of_lt_of_le hw1 h2n), addr_w]
                simp only [hRt, hw, List.getD_eq_getElem?_getD, List.getElem?_take, hw1, if_true]
              rw [List.getD_append_right _ _ _ _ (by omega)]
              simp [hpn, hR1, ← hn]
          · simp [hp]
        · simp [hj0]
      · simp only [hq, decide_false, Bool.false_eq_true, if_false]
        have := jlt (g := g) j (g + 2) (by omega)
        have hQt := hQ j.val s
        refine wrD_congr _ _ _ _ _ (fun o ho => ?_)
        have hj := jlt (g := g) j o ho
        rw [Nat.add_assoc, hR _ (by omega) (by
            rw [addr_wq k q g P Q n s j o ho]; exact hrange (Q (j.val, n, s) - 1) (by omega) _ (by omega)),
          addr_wq k q g P Q n s j o ho]
        congr 1; ring
    simp only [core, hgt, hne, decide_false, Bool.false_eq_true, if_false, decide_eq_true_eq,
      hst0, hst1, hwrj, hsym] at hk
    obtain ⟨hz, e1, e2⟩ := hk
    exact ⟨fun h0 => hz (by simp [h0]), e1, e2⟩
  refine ⟨?_, ?_, fun t ht => (step t ht.le).2 ht |>.2⟩
  · have hT := TT_pos c n
    exact ((step 0 (by omega)).2 hT).1 rfl
  · exact (step (TT c n) le_rfl).1 rfl

end main

end TMC.Succ
