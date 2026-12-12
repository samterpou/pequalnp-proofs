import PEqualNP.TMC.Widen
import PEqualNP.TMC.Mul
import PEqualNP.TMC.TimedNum
import PEqualNP.TMC.Calc
import PEqualNP.TMC.Stack
set_option linter.dupNamespace false

/-! # In-place program calculus on 8 stacks

`Go p X Y t`: from stack 0 = `X` (all else empty, state `none`) the program `p` reaches stack 0 = `Y`
(all else empty, state `none`) in `t` steps. `Impl p ea eb f T L`: `p` rewrites `ea a ++ R` to
`eb (f a) ++ R` for every rest `R`, within `T N` steps where `N` is the total length, with the
new total length at most `L N`. Sequencing is `Prog.seq` (no machine-composition overhead), and
loops are `Prog.whil` with `Run.whil_iter`, so this is the layer for loop bodies. -/

namespace TMC.Impl
open TMC Prog TMC.Widen TMC.Mul TMC.Add

def S0 (X : List Bool) : BS 8 := mk8 X [] [] [] [] [] [] []

def Go (p : BP 8) (X Y : List Bool) (t : ℕ) : Prop := Run p (none, S0 X) (none, S0 Y) t

/-- Move stack 1 back onto stack 0, keeping the order. -/
def back : BP 8 := .seq (moveTo 1 [2]) (moveTo 2 [0])

theorem back_run (v : Option Bool) (Y : List Bool) :
    Run back (v, mk8 [] Y [] [] [] [] [] []) (none, S0 Y) (4 * Y.length + 4) := by
  have h1 := moveTo_run (1 : Fin 8) [2] (by simp) (by simp) v (mk8 [] Y [] [] [] [] [] [])
  have e1 : moveToS (1 : Fin 8) [2] (mk8 [] Y [] [] [] [] [] []) = mk8 [] [] Y.reverse [] [] [] [] [] := by
    funext k; fin_cases k <;> simp [moveToS, mk8]
  rw [e1] at h1
  have h2 := moveTo_run (2 : Fin 8) [0] (by simp) (by simp) none (mk8 [] [] Y.reverse [] [] [] [] [])
  have e2 : moveToS (2 : Fin 8) [0] (mk8 [] [] Y.reverse [] [] [] [] []) = S0 Y := by
    funext k; fin_cases k <;> simp [moveToS, mk8, S0]
  rw [e2] at h2
  refine (Run.seq h1 h2).retime ?_
  simp [mk8]; ring

theorem wid_mk (a b : List Bool) :
    wid (mk a b [] [] [] []) (fun _ : Fin 8 => ([] : List Bool)) = mk8 a b [] [] [] [] [] [] := by
  funext k; fin_cases k <;> simp [wid, mk, mk8]

/-- Lift a 6-stack program ending with the result on stack 1. -/
def lift6 (p : BP 6) : BP 8 := .seq (widP (by omega) p) back

theorem lift6_go {p : BP 6} {X Y : List Bool} {t : ℕ}
    (h : Run p (none, mk X [] [] [] [] []) (none, mk [] Y [] [] [] []) t) :
    Go (lift6 p) X Y (t + (4 * Y.length + 4)) := by
  have := widP_run (m := 8) (by omega) (fun _ => []) h
  simp only [wid_mk] at this
  exact Run.seq this (back_run none Y)

/-- Lift an 8-stack program ending with the result on stack 1. -/
def lift8 (p : BP 8) : BP 8 := .seq p back

theorem lift8_go {p : BP 8} {X Y : List Bool} {t : ℕ}
    (h : Run p (none, mk8 X [] [] [] [] [] [] []) (none, mk8 [] Y [] [] [] [] [] []) t) :
    Go (lift8 p) X Y (t + (4 * Y.length + 4)) :=
  Run.seq h (back_run none Y)

structure Impl {α β : Type} (p : BP 8) (ea : α → List Bool) (eb : β → List Bool) (f : α → β)
    (T L : ℕ → ℕ) : Prop where
  go : ∀ a R, ∃ t, t ≤ T (ea a ++ R).length ∧ Go p (ea a ++ R) (eb (f a) ++ R) t
  len : ∀ a R, (eb (f a) ++ R).length ≤ L (ea a ++ R).length
  mT : Monotone T
  mL : Monotone L

theorem Impl.seq {α β γ : Type} {p q : BP 8} {ea : α → List Bool} {eb : β → List Bool}
    {ec : γ → List Bool} {f : α → β} {g : β → γ} {T₁ L₁ T₂ L₂ : ℕ → ℕ}
    (h₁ : Impl p ea eb f T₁ L₁) (h₂ : Impl q eb ec g T₂ L₂) :
    Impl (.seq p q) ea ec (fun a => g (f a)) (fun N => T₁ N + T₂ (L₁ N)) (fun N => L₂ (L₁ N)) := by
  refine ⟨fun a R => ?_, fun a R => ?_, fun x y h => ?_, fun x y h => h₂.mL (h₁.mL h)⟩
  · obtain ⟨t₁, ht₁, r₁⟩ := h₁.go a R
    obtain ⟨t₂, ht₂, r₂⟩ := h₂.go (f a) R
    exact ⟨_, Nat.add_le_add ht₁ (ht₂.trans (h₂.mT (h₁.len a R))), Run.seq r₁ r₂⟩
  · exact (h₂.len (f a) R).trans (h₂.mL (h₁.len a R))
  · exact Nat.add_le_add (h₁.mT h) (h₂.mT (h₁.mL h))

/-- **Frame**: anything below the operands is carried along. -/
theorem Impl.frame {α β γ : Type} {p : BP 8} {ea : α → List Bool} {eb : β → List Bool}
    {f : α → β} {T L : ℕ → ℕ} (ec : γ → List Bool) (h : Impl p ea eb f T L) :
    Impl p (fun q : α × γ => ea q.1 ++ ec q.2) (fun q : β × γ => eb q.1 ++ ec q.2)
      (fun q => (f q.1, q.2)) T L := by
  refine ⟨fun q R => ?_, fun q R => ?_, h.mT, h.mL⟩
  · obtain ⟨t, ht, r⟩ := h.go q.1 (ec q.2 ++ R)
    simp only [List.append_assoc] at ht r ⊢
    exact ⟨t, ht, r⟩
  · have := h.len q.1 (ec q.2 ++ R)
    simpa only [List.append_assoc] using this

/-- Same program, new typed view. -/
theorem Impl.retype {α α' β β' : Type} {p : BP 8} {ea : α → List Bool} {eb : β → List Bool}
    {f : α → β} {T L : ℕ → ℕ} (ea' : α' → List Bool) (eb' : β' → List Bool) (f' : α' → β')
    (φ : α' → α) (hin : ∀ x, ea' x = ea (φ x)) (hout : ∀ x, eb' (f' x) = eb (f (φ x)))
    (h : Impl p ea eb f T L) : Impl p ea' eb' f' T L := by
  refine ⟨fun x R => ?_, fun x R => ?_, h.mT, h.mL⟩
  · rw [hin, hout]; exact h.go (φ x) R
  · rw [hin, hout]; exact h.len (φ x) R

/-- Weaken the bounds. -/
theorem Impl.mono {α β : Type} {p : BP 8} {ea : α → List Bool} {eb : β → List Bool}
    {f : α → β} {T L T' L' : ℕ → ℕ} (h : Impl p ea eb f T L) (hT : ∀ N, T N ≤ T' N)
    (hL : ∀ N, L N ≤ L' N) (mT : Monotone T') (mL : Monotone L') : Impl p ea eb f T' L' :=
  ⟨fun a R => by obtain ⟨t, ht, r⟩ := h.go a R; exact ⟨t, ht.trans (hT _), r⟩,
   fun a R => (h.len a R).trans (hL _), mT, mL⟩

/-- Package a 6-stack "stack 0 → stack 1" run lemma as an `Impl`. -/
theorem impl6 {α β : Type} {p : BP 6} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    {T₀ : ℕ → ℕ} (e g : ℕ) (mT₀ : Monotone T₀)
    (hrun : ∀ a R, ∃ t, t ≤ T₀ (ea a ++ R).length ∧
      Run p (none, mk (ea a ++ R) [] [] [] [] []) (none, mk [] (eb (f a) ++ R) [] [] [] []) t)
    (hlen : ∀ a R, (eb (f a) ++ R).length ≤ e * (ea a ++ R).length + g) :
    Impl (lift6 p) ea eb f (fun N => T₀ N + (4 * (e * N + g) + 4)) (fun N => e * N + g) := by
  refine ⟨fun a R => ?_, hlen, fun x y h => ?_, TimedNum.monoLin e g⟩
  · obtain ⟨t, ht, hr⟩ := hrun a R
    exact ⟨_, Nat.add_le_add ht (by have := hlen a R; omega), lift6_go hr⟩
  · have := mT₀ h; have := Nat.mul_le_mul_left e h; show _ ≤ _; omega

/-- Package an 8-stack "stack 0 → stack 1" run lemma as an `Impl`. -/
theorem impl8 {α β : Type} {p : BP 8} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    {T₀ : ℕ → ℕ} (e g : ℕ) (mT₀ : Monotone T₀)
    (hrun : ∀ a R, ∃ t, t ≤ T₀ (ea a ++ R).length ∧
      Run p (none, mk8 (ea a ++ R) [] [] [] [] [] [] []) (none, mk8 [] (eb (f a) ++ R) [] [] [] [] [] []) t)
    (hlen : ∀ a R, (eb (f a) ++ R).length ≤ e * (ea a ++ R).length + g) :
    Impl (lift8 p) ea eb f (fun N => T₀ N + (4 * (e * N + g) + 4)) (fun N => e * N + g) := by
  refine ⟨fun a R => ?_, hlen, fun x y h => ?_, TimedNum.monoLin e g⟩
  · obtain ⟨t, ht, hr⟩ := hrun a R
    exact ⟨_, Nat.add_le_add ht (by have := hlen a R; omega), lift8_go hr⟩
  · have := mT₀ h; have := Nat.mul_le_mul_left e h; show _ ≤ _; omega

/-! ## Natural-number operations -/

section nat
open TMC.AddBits TMC.ZipNat TMC.Cmp TMC.ZipN TMC.Calc TMC.MulMath TMC.MulPass PEqualNP.CircuitLowerBounds

abbrev E2N : ℕ × ℕ → List Bool := fun p => encodeNat p.1 ++ encodeNat p.2

theorem len_pairs_bits (a : ℕ) : (pairs (Nat.bits a)).length = 2 * (Nat.bits a).length := length_pairs _

/-- Any `progNR` calculator operation, in place. -/
theorem progNR_impl (stp o : Bool → Bool → Bool → Bool) (fe : Bool → List Bool) (clr : Bool → Bool)
    (f : ℕ × ℕ → ℕ) (hfe : ∀ c, (fe c).length ≤ 1)
    (hf : ∀ p : ℕ × ℕ, f p = if clr (st stp (Nat.bits p.1) (Nat.bits p.2)
      (max (Nat.bits p.1).length (Nat.bits p.2).length)) then 0
      else val (resN stp o fe (Nat.bits p.1) (Nat.bits p.2)))
    (hl : ∀ p : ℕ × ℕ, (encodeNat (f p)).length ≤ (E2N p).length + 2) :
    Impl (lift6 (progNR stp o fe clr)) E2N encodeNat f (fun N => 12 * N + 50) (fun N => N + 2) := by
  refine ⟨fun p R => ?_, fun p R => ?_, TimedNum.monoLin 12 50, fun x y h => by show x + 2 ≤ y + 2; omega⟩
  · obtain ⟨t, ht, hr⟩ := progNR_run stp o fe clr (Nat.bits p.1) (Nat.bits p.2) R hfe
    have hout : encodeNat (f p) = pairs (if clr (st stp (Nat.bits p.1) (Nat.bits p.2)
          (max (Nat.bits p.1).length (Nat.bits p.2).length)) then [] else
          norm (resN stp o fe (Nat.bits p.1) (Nat.bits p.2))) ++ [false] := by
      rw [hf]
      split_ifs
      · rfl
      · show pairs (Nat.bits _) ++ [false] = _
        rw [bits_val_norm]
    have e_in : E2N p ++ R = pairs (Nat.bits p.1) ++ false :: (pairs (Nat.bits p.2) ++ false :: R) := by
      simp [E2N, encodeNat, pairs]
    have e_out : encodeNat (f p) ++ R = pairs (if clr (st stp (Nat.bits p.1) (Nat.bits p.2)
          (max (Nat.bits p.1).length (Nat.bits p.2).length)) then [] else
          norm (resN stp o fe (Nat.bits p.1) (Nat.bits p.2))) ++ false :: R := by
      rw [hout]; simp
    have hg := lift6_go hr
    rw [← e_in, ← e_out] at hg
    refine ⟨_, ?_, hg⟩
    have h1 := hl p
    have h2 := len_pairs_bits p.1
    have h3 := len_pairs_bits p.2
    have : (E2N p ++ R).length = (pairs (Nat.bits p.1)).length + (pairs (Nat.bits p.2)).length + 2 + R.length := by
      rw [e_in]; simp; omega
    simp only [List.length_append] at *
    have hm : max (Nat.bits p.1).length (Nat.bits p.2).length ≤ (Nat.bits p.1).length + (Nat.bits p.2).length :=
      max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    omega
  · have := hl p; simp only [List.length_append] at *; omega

theorem addImpl : Impl (lift6 (progNR (fun c x y => maj x y c) (fun c x y => sbit x y c) cst (fun _ => false)))
    E2N encodeNat (fun p => p.1 + p.2) (fun N => 12 * N + 50) (fun N => N + 2) := by
  refine progNR_impl _ _ _ _ (fun p => p.1 + p.2) (fun c => by cases c <;> simp [cst]) (fun p => ?_) (fun p => ?_)
  · simp only [Bool.false_eq_true, ite_false, resN, obits, st_add]
    have hadd := addc_prefix false (Nat.bits p.1) (Nat.bits p.2) _ le_rfl
    rw [List.drop_eq_nil_of_le (le_max_left _ _), List.drop_eq_nil_of_le (le_max_right _ _)] at hadd
    have hcst : ∀ c, addc c [] [] = cst c := fun c => by cases c <;> simp [addc, cst]
    rw [hcst] at hadd
    have : (List.map (fun j => sbit (hd0 (List.drop j (Nat.bits p.1))) (hd0 (List.drop j (Nat.bits p.2)))
        (cs false (Nat.bits p.1) (Nat.bits p.2) j)) (List.range (max (Nat.bits p.1).length (Nat.bits p.2).length))) =
        List.map (ob false (Nat.bits p.1) (Nat.bits p.2)) (List.range (max (Nat.bits p.1).length (Nat.bits p.2).length)) := rfl
    rw [this, ← hadd, TMC.MulMath.val_addc, val_bits, val_bits]
    simp
  · have := TimedNum.addTB.len p; simp only [NumKit.E2N] at this; simpa using this

theorem subImpl : Impl (lift6 (progNR TMC.Sub.bor TMC.Sub.dif (fun _ => []) id))
    E2N encodeNat (fun p => p.1 - p.2) (fun N => 12 * N + 50) (fun N => N + 2) := by
  refine progNR_impl _ _ _ _ (fun p => p.1 - p.2) (by simp) (fun p => ?_) (fun p => ?_)
  · have hi := TMC.Sub.sub_inv (Nat.bits p.1) (Nat.bits p.2) (max (Nat.bits p.1).length (Nat.bits p.2).length)
    have hl := TMC.Sub.val_obits_lt TMC.Sub.bor TMC.Sub.dif (Nat.bits p.1) (Nat.bits p.2)
      (max (Nat.bits p.1).length (Nat.bits p.2).length)
    rw [val_take_len _ _ (le_max_left _ _), val_take_len _ _ (le_max_right _ _), val_bits, val_bits] at hi
    simp only [resN, List.append_nil, id]
    generalize val (obits TMC.Sub.bor TMC.Sub.dif (Nat.bits p.1) (Nat.bits p.2) _) = vo at *
    generalize 2 ^ _ = P at *
    cases h : st TMC.Sub.bor (Nat.bits p.1) (Nat.bits p.2) (max (Nat.bits p.1).length (Nat.bits p.2).length) <;>
      simp [h] at hi ⊢ <;> omega
  · have := TimedNum.subTB.len p; simp only [NumKit.E2N] at this; simp at this ⊢; omega

theorem mulImpl : Impl (lift8 mulProg) E2N encodeNat (fun p => p.1 * p.2)
    (fun N => (10 * N ^ 2 + 20 * N + 60) + (4 * (1 * N + 0) + 4)) (fun N => 1 * N + 0) := by
  refine impl8 1 0 (fun x y h => by have := Nat.pow_le_pow_left h 2; show _ ≤ _; omega)
    (fun p R => ?_) (fun p R => ?_)
  · obtain ⟨t, ht, hr⟩ := mulProg_run (Nat.bits p.1) (Nat.bits p.2) R
    have hv : val (Ps (Nat.bits p.1) (Nat.bits p.2) (Nat.bits p.1).length) = p.1 * p.2 := by
      rw [TMC.MulMath.val_Ps, List.take_of_length_le le_rfl, val_bits, val_bits]
    have e_in : E2N p ++ R = pairs (Nat.bits p.1) ++ false :: (pairs (Nat.bits p.2) ++ false :: R) := by
      simp [E2N, encodeNat, pairs]
    have e_out : encodeNat (p.1 * p.2) ++ R =
        pairs (norm (Ps (Nat.bits p.1) (Nat.bits p.2) (Nat.bits p.1).length)) ++ false :: R := by
      rw [← hv]; show pairs (Nat.bits _) ++ [false] ++ R = _; rw [bits_val_norm]; simp
    rw [e_in, e_out]
    refine ⟨t, ht.trans ?_, hr⟩
    have h2 := len_pairs_bits p.1
    have h3 := len_pairs_bits p.2
    simp only [List.length_append, List.length_cons] at *
    nlinarith
  · have := TimedNum.mulTB.len p; simp only [NumKit.E2N] at this; simp at this ⊢; omega

theorem wid_mk0 (a : List Bool) :
    wid (mk a [] [] [] [] []) (fun _ : Fin 8 => ([] : List Bool)) = S0 a := by
  funext k; fin_cases k <;> simp [wid, mk, S0, mk8]

/-- Push a constant, in one step. -/
def pushI (k : ℕ) : BP 8 := widP (by omega) (.blk (pushL 0 (encodeNat k).reverse .done))

theorem pushImpl (k : ℕ) : Impl (pushI k) (fun _ : Unit => ([] : List Bool)) encodeNat (fun _ => k)
    (fun _ => 1) (fun N => 1 * N + (encodeNat k).length) := by
  refine ⟨fun _ R => ⟨1, le_rfl, ?_⟩, fun _ R => by simp; omega, fun _ _ _ => le_rfl, TimedNum.monoLin 1 _⟩
  have h := Run.blk (pushL 0 (encodeNat k).reverse .done) (none, mk R [] [] [] [] [])
  rw [run_pushL] at h
  have e : Blk.run (Blk.done : BB 6) ((none : Option Bool), Function.update (mk R [] [] [] [] []) 0
      ((encodeNat k).reverse.reverse ++ mk R [] [] [] [] [] 0)) = (none, mk (encodeNat k ++ R) [] [] [] [] []) := by
    simp only [Blk.run]; congr 1; funext j; fin_cases j <;> simp [mk, Function.update_apply]
  rw [e] at h
  have := widP_run (m := 8) (by omega) (fun _ => []) h
  simp only [wid_mk0] at this
  exact this

/-- Drop the top number. -/
def dropI : BP 8 := movePairs 0 []

theorem dropImpl : Impl dropI encodeNat (fun _ : Unit => ([] : List Bool)) (fun _ => ())
    (fun N => 1 * N + 3) (fun N => 1 * N + 0) := by
  refine ⟨fun a R => ?_, fun a R => by simp, TimedNum.monoLin 1 3, TimedNum.monoLin 1 0⟩
  have h := movePairs_run (0 : Fin 8) [] (by simp) (by simp) (Nat.bits a) R none (S0 (encodeNat a ++ R))
    (by simp [S0, mk8, encodeNat, pairs])
  have e : (fun k => if k = (0 : Fin 8) then R else if k ∈ ([] : List (Fin 8)) then
      pairs (Nat.bits a).reverse ++ S0 (encodeNat a ++ R) k else S0 (encodeNat a ++ R) k) = S0 R := by
    funext k; fin_cases k <;> simp [S0, mk8]
  rw [e] at h
  refine ⟨_, ?_, h⟩
  have := len_pairs_bits a
  simp [encodeNat] at this ⊢; omega

abbrev E3N : ℕ × ℕ × ℕ → List Bool := fun p => encodeNat p.1 ++ encodeNat p.2.1 ++ encodeNat p.2.2

theorem len_enc (a : ℕ) : (encodeNat a).length = 2 * (Nat.bits a).length + 1 := by
  have := len_pairs_bits a; simp [encodeNat] at this ⊢; omega

theorem dupImpl : Impl (lift6 TMC.Stack.dupP) encodeNat E2N (fun a => (a, a))
    (fun N => (4 * N + 16) + (4 * (2 * N + 0) + 4)) (fun N => 2 * N + 0) := by
  refine impl6 2 0 (TimedNum.monoLin 4 16) (fun a R => ?_) (fun a R => ?_)
  · have h := TMC.Stack.dupP_run (Nat.bits a) R
    rw [← TMC.Stack.enc_split] at h
    have e : pairs (Nat.bits a) ++ false :: (encodeNat a ++ R) = E2N (a, a) ++ R := by
      rw [TMC.Stack.enc_split]; simp [E2N, TMC.Stack.enc_split]
    rw [e] at h
    refine ⟨_, ?_, h⟩
    have := len_enc a; simp only [List.length_append]; omega
  · have := len_enc a; simp only [E2N, List.length_append]; omega

theorem swapImpl : Impl (lift6 TMC.Stack.swapP) E2N E2N (fun p => (p.2, p.1))
    (fun N => (4 * N + 20) + (4 * (1 * N + 0) + 4)) (fun N => 1 * N + 0) := by
  refine impl6 1 0 (TimedNum.monoLin 4 20) (fun p R => ?_) (fun p R => ?_)
  · obtain ⟨t, ht, h⟩ := TMC.Stack.swapP_run (Nat.bits p.1) (Nat.bits p.2) R
    have e1 : pairs (Nat.bits p.1) ++ false :: (pairs (Nat.bits p.2) ++ false :: R) = E2N p ++ R := by
      simp [E2N, TMC.Stack.enc_split]
    have e2 : pairs (Nat.bits p.2) ++ false :: (pairs (Nat.bits p.1) ++ false :: R) = E2N (p.2, p.1) ++ R := by
      simp [E2N, TMC.Stack.enc_split]
    rw [e1, e2] at h
    refine ⟨t, ht.trans ?_, h⟩
    have := len_enc p.1; have := len_enc p.2; simp only [E2N, List.length_append]; omega
  · simp only [E2N, List.length_append]; omega

theorem overImpl : Impl (lift6 TMC.Stack.overP) E2N E3N (fun p => (p.2, p.1, p.2))
    (fun N => (6 * N + 30) + (4 * (2 * N + 0) + 4)) (fun N => 2 * N + 0) := by
  refine impl6 2 0 (TimedNum.monoLin 6 30) (fun p R => ?_) (fun p R => ?_)
  · obtain ⟨t, ht, h⟩ := TMC.Stack.overP_run (Nat.bits p.1) (Nat.bits p.2) R
    have e1 : pairs (Nat.bits p.1) ++ (false :: (pairs (Nat.bits p.2) ++ (false :: R))) = E2N p ++ R := by
      simp [E2N, TMC.Stack.enc_split]
    have e2 : pairs (Nat.bits p.2) ++ (false :: (pairs (Nat.bits p.1) ++ (false :: (pairs (Nat.bits p.2) ++ (false :: R))))) =
        E3N (p.2, p.1, p.2) ++ R := by
      simp [E3N, TMC.Stack.enc_split]
    rw [e2, e1] at h
    refine ⟨t, ht.trans ?_, h⟩
    have := len_enc p.1; have := len_enc p.2; simp only [E2N, List.length_append]; omega
  · have := len_enc p.1; have := len_enc p.2; simp only [E2N, E3N, List.length_append]; omega

theorem rotImpl : Impl (lift6 TMC.Stack.rotP) E3N E3N (fun p => (p.2.1, p.2.2, p.1))
    (fun N => (4 * N + 30) + (4 * (1 * N + 0) + 4)) (fun N => 1 * N + 0) := by
  refine impl6 1 0 (TimedNum.monoLin 4 30) (fun p R => ?_) (fun p R => ?_)
  · obtain ⟨t, ht, h⟩ := TMC.Stack.rotP_run (Nat.bits p.1) (Nat.bits p.2.1) (Nat.bits p.2.2) R
    have e1 : pairs (Nat.bits p.1) ++ (false :: (pairs (Nat.bits p.2.1) ++ (false :: (pairs (Nat.bits p.2.2) ++ (false :: R))))) =
        E3N p ++ R := by
      simp [E3N, TMC.Stack.enc_split]
    have e2 : pairs (Nat.bits p.2.1) ++ (false :: (pairs (Nat.bits p.2.2) ++ (false :: (pairs (Nat.bits p.1) ++ (false :: R))))) =
        E3N (p.2.1, p.2.2, p.1) ++ R := by
      simp [E3N, TMC.Stack.enc_split]
    rw [e2, e1] at h
    refine ⟨t, ht.trans ?_, h⟩
    have := len_enc p.1; have := len_enc p.2.1; have := len_enc p.2.2
    simp only [E3N, List.length_append]; omega
  · simp only [E3N, List.length_append]; omega

end nat

end TMC.Impl
