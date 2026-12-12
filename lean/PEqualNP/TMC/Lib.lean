import PEqualNP.TMC.Core

/-!
# TMC library: the Bool-stack model and verified subroutines

Model: stacks `Fin n`, every stack over `Bool`, machine state `Option Bool` (a one-symbol
accumulator). Subroutines start and end with the accumulator holding anything / `none`.
-/

namespace TMC
open Prog

variable {n : ℕ}

/-- Bool-stack programs with an accumulator. -/
abbrev BP (n : ℕ) := Prog (fun _ : Fin n => Bool) (Option Bool)
abbrev BB (n : ℕ) := Blk (fun _ : Fin n => Bool) (Option Bool)
abbrev BS (n : ℕ) := Fin n → List Bool

namespace B

/-- `acc := top of a`. -/
def peekA (a : Fin n) (b : BB n) : BB n := .peek a (fun _ o => o) b
/-- `acc := top of a`, and drop it. -/
def popA (a : Fin n) (b : BB n) : BB n := .pop a (fun _ o => o) b
/-- push `acc` (as `false` when empty) on `a`. -/
def pushA (a : Fin n) (b : BB n) : BB n := .push a (fun v => v.getD false) b
/-- push a constant. -/
def pushC (a : Fin n) (x : Bool) (b : BB n) : BB n := .push a (fun _ => x) b
/-- clear the accumulator. -/
def clr (b : BB n) : BB n := .load (fun _ => none) b

end B

/-- Is the accumulator full? -/
def full : Option Bool → Bool := fun v => v.isSome

/-- Move every symbol of `a` onto `b` (reversing). -/
def move (a b : Fin n) : BP n :=
  .seq (.blk (B.peekA a .done))
    (.whil full (.blk (B.popA a (B.pushA b (B.peekA a .done)))))

theorem move_run (a b : Fin n) (hab : a ≠ b) (v : Option Bool) (S : BS n) :
    Run (move a b) (v, S)
      (none, Function.update (Function.update S a []) b ((S a).reverse ++ S b))
      (2 * (S a).length + 2) := by
  set l := S a with hl
  set m := S b with hm
  let F : ℕ → Option Bool × BS n := fun i =>
    ((l.drop i).head?, Function.update (Function.update S a (l.drop i)) b ((l.take i).reverse ++ m))
  have hF0 : F 0 = ((S a).head?, S) := by
    simp only [F, List.drop_zero, List.take_zero, List.reverse_nil, List.nil_append, hl, hm]
    congr 1
    funext k
    by_cases hk : k = b
    · subst hk; simp
    · by_cases hka : k = a
      · subst hka; simp [hk]
      · simp [hk, hka]
  have hFn : F l.length = (none, Function.update (Function.update S a []) b (l.reverse ++ m)) := by
    simp [F]
  have key := Run.whil_iter (c := full)
    (body := .blk (B.popA a (B.pushA b (B.peekA a .done)))) l.length F (fun _ => 1)
    (fun i hi => by
      refine ⟨?_, ?_⟩
      · simp [F, full, List.head?_drop, hi]
      · have := Run.blk (B.popA a (B.pushA b (B.peekA a .done))) (F i)
        refine Run.reto this ?_
        simp only [F, Blk.run, B.popA, B.pushA, B.peekA]
        have hab' : b ≠ a := Ne.symm hab
        simp only [Function.update_self, Function.update_of_ne hab', ne_eq]
        obtain ⟨x, hx⟩ : ∃ x, l[i]? = some x := Option.isSome_iff_exists.mp (by simp [hi])
        have hd : l.drop i = x :: l.drop (i + 1) := by
          rw [List.drop_eq_getElem_cons (by omega)]
          simp [List.getElem?_eq_getElem (by omega : i < l.length)] at hx
          rw [← hx]
        simp only [hd, List.head?_cons, List.tail_cons, Option.getD_some]
        refine Prod.ext ?_ ?_
        · simp [Function.update_of_ne hab]
        · funext k
          rw [List.take_succ, List.getElem?_eq_getElem (by omega : i < l.length)]
          have hx' : l[i] = x := by
            rw [List.getElem?_eq_getElem (by omega : i < l.length)] at hx; exact Option.some.inj hx
          by_cases hk : k = b
          · subst hk; simp [hx', Function.update_apply, hab]
          · by_cases hka : k = a
            · subst hka; simp [hk]
            · simp [hk, hka])
    (by simp [F, full])
  have h1 := Run.blk (B.peekA a .done : BB n) (v, S)
  have h1' : Run (.blk (B.peekA a .done) : BP n) (v, S) (F 0) 1 := by
    refine Run.reto h1 ?_
    rw [hF0]; rfl
  have := Run.seq h1' key
  rw [hFn] at this
  refine Run.retime this ?_
  simp
  ring

/-- push `acc` onto every stack of `bs`. -/
def pushAll (bs : List (Fin n)) (b : BB n) : BB n := bs.foldr (fun k acc => B.pushA k acc) b

theorem run_pushAll (bs : List (Fin n)) (hbs : bs.Nodup) (b : BB n) (v : Option Bool) (S : BS n) :
    Blk.run (pushAll bs b) (v, S) =
      Blk.run b (v, fun k => if k ∈ bs then v.getD false :: S k else S k) := by
  induction bs generalizing S with
  | nil => simp [pushAll]
  | cons c bs ih =>
    rw [List.nodup_cons] at hbs
    show Blk.run (B.pushA c (pushAll bs b)) (v, S) = _
    simp only [B.pushA, Blk.run]
    rw [ih hbs.2]
    congr 2
    funext k
    by_cases hk : k = c
    · subst hk; simp [hbs.1]
    · by_cases hk2 : k ∈ bs <;> simp [hk, hk2, Function.update_apply]

/-- Pop all of `a`, pushing each symbol onto every stack in `bs`. -/
def moveTo (a : Fin n) (bs : List (Fin n)) : BP n :=
  .seq (.blk (B.peekA a .done))
    (.whil full (.blk (B.popA a (pushAll bs (B.peekA a .done)))))

/-- The stacks after `moveTo a bs`. -/
def moveToS (a : Fin n) (bs : List (Fin n)) (S : BS n) : BS n :=
  fun k => if k = a then [] else if k ∈ bs then (S a).reverse ++ S k else S k

theorem moveTo_run (a : Fin n) (bs : List (Fin n)) (ha : a ∉ bs) (hbs : bs.Nodup)
    (v : Option Bool) (S : BS n) :
    Run (moveTo a bs) (v, S) (none, moveToS a bs S) (2 * (S a).length + 2) := by
  obtain ⟨l, hl⟩ : ∃ l, S a = l := ⟨_, rfl⟩
  rw [hl]
  let G : ℕ → BS n := fun i k =>
    if k = a then l.drop i else if k ∈ bs then (l.take i).reverse ++ S k else S k
  let F : ℕ → Option Bool × BS n := fun i => ((l.drop i).head?, G i)
  have hG0 : G 0 = S := by
    funext k; by_cases hk : k = a
    · subst hk; simp [G, hl]
    · by_cases hk2 : k ∈ bs <;> simp [G, hk, hk2]
  have key := Run.whil_iter (c := full)
    (body := .blk (B.popA a (pushAll bs (B.peekA a .done)))) l.length F (fun _ => 1)
    (fun i hi => by
      refine ⟨by show full ((l.drop i).head?) = true
                 rw [List.head?_drop, List.getElem?_eq_getElem hi]; rfl, ?_⟩
      refine Run.reto (Run.blk _ (F i)) ?_
      have hx : l.drop i = l[i] :: l.drop (i + 1) := List.drop_eq_getElem_cons hi
      have hGa : G i a = l[i] :: l.drop (i + 1) := by
        show (if a = a then l.drop i else _) = _; rw [if_pos rfl, hx]
      simp only [F, Blk.run, B.popA]
      rw [hGa]
      simp only [List.head?_cons, List.tail_cons]
      rw [run_pushAll bs hbs]
      simp only [B.peekA, Blk.run, Option.getD_some]
      refine Prod.ext ?_ ?_
      · simp [ha, Function.update_apply]
      · funext k
        simp only [G, Function.update_apply]
        by_cases hk : k = a
        · subst hk; simp [ha]
        · by_cases hk2 : k ∈ bs
          · simp only [hk, hk2, if_false, if_true, List.take_add_one, List.getElem?_eq_getElem hi,
              Option.toList_some, List.reverse_append, List.reverse_singleton, List.singleton_append,
              List.cons_append, List.nil_append]
          · simp [hk, hk2])
    (by simp [F, full])
  have h1 : Run (.blk (B.peekA a .done) : BP n) (v, S) (F 0) 1 := by
    refine Run.reto (Run.blk _ _) ?_
    simp only [F, B.peekA, Blk.run, List.drop_zero, hG0, hl]
  refine Run.retime (Run.reto (Run.seq h1 key) ?_) ?_
  · simp only [F, G, List.drop_length, List.head?_nil, List.take_length]
    show _ = (none, fun k => if k = a then [] else if k ∈ bs then (S a).reverse ++ S k else S k)
    rw [hl]
  · simp; ring

theorem moveToS_apply (a : Fin n) (bs : List (Fin n)) (S : BS n) (k : Fin n) :
    moveToS a bs S k = if k = a then [] else if k ∈ bs then (S a).reverse ++ S k else S k := rfl

namespace LW
variable {α : Type} (q : α → Bool)

theorem len_le (l : List α) : (l.takeWhile q).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons x t ih => cases h : q x <;> simp [List.takeWhile_cons, h]; omega

theorem drop_len (l : List α) : l.drop (l.takeWhile q).length = l.dropWhile q := by
  induction l with
  | nil => simp
  | cons x t ih => cases h : q x <;> simp [List.takeWhile_cons, List.dropWhile_cons, h, ih]

theorem take_len (l : List α) : l.take (l.takeWhile q).length = l.takeWhile q := by
  induction l with
  | nil => simp
  | cons x t ih => cases h : q x <;> simp [List.takeWhile_cons, h, ih]

theorem sat (l : List α) : ∀ i (hi : i < (l.takeWhile q).length),
    ∃ hl : i < l.length, q (l[i]'hl) = true := by
  induction l with
  | nil => intro i hi; simp at hi
  | cons x t ih =>
    intro i hi
    cases h : q x
    · simp [List.takeWhile_cons, h] at hi
    · simp only [List.takeWhile_cons, h, ite_true, List.length_cons] at hi
      rcases i with _ | i
      · exact ⟨by simp, by simpa using h⟩
      · obtain ⟨hl, hq⟩ := ih i (by omega)
        exact ⟨by simp; omega, by simpa using hq⟩

theorem head_not (l : List α) (x : α) (h : (l.dropWhile q).head? = some x) : q x = false := by
  induction l with
  | nil => simp at h
  | cons y t ih =>
    cases hy : q y
    · simp [List.dropWhile_cons, hy] at h; subst h; exact hy
    · simp [List.dropWhile_cons, hy] at h; exact ih h

end LW

/-- Does the accumulator hold a symbol satisfying `q`? -/
def accSat (q : Bool → Bool) : Option Bool → Bool
  | some x => q x
  | none => false

/-- Pop from `a` while its top satisfies `q`, pushing each symbol onto every stack in `bs`. -/
def moveWhile (a : Fin n) (q : Bool → Bool) (bs : List (Fin n)) : BP n :=
  .seq (.blk (B.peekA a .done))
    (.whil (accSat q) (.blk (B.popA a (pushAll bs (B.peekA a .done)))))

/-- The stacks after `moveWhile a q bs`. -/
def moveWhileS (a : Fin n) (q : Bool → Bool) (bs : List (Fin n)) (S : BS n) : BS n :=
  fun k => if k = a then (S a).dropWhile q
    else if k ∈ bs then ((S a).takeWhile q).reverse ++ S k else S k

theorem moveWhile_run (a : Fin n) (q : Bool → Bool) (bs : List (Fin n)) (ha : a ∉ bs)
    (hbs : bs.Nodup) (v : Option Bool) (S : BS n) :
    Run (moveWhile a q bs) (v, S) (((S a).dropWhile q).head?, moveWhileS a q bs S)
      (2 * ((S a).takeWhile q).length + 2) := by
  obtain ⟨l, hl⟩ : ∃ l, S a = l := ⟨_, rfl⟩
  rw [hl]
  let N := (l.takeWhile q).length
  let G : ℕ → BS n := fun i k =>
    if k = a then l.drop i else if k ∈ bs then (l.take i).reverse ++ S k else S k
  let F : ℕ → Option Bool × BS n := fun i => ((l.drop i).head?, G i)
  have hG0 : G 0 = S := by
    funext k; by_cases hk : k = a
    · subst hk; simp [G, hl]
    · by_cases hk2 : k ∈ bs <;> simp [G, hk, hk2]
  have key := Run.whil_iter (c := accSat q)
    (body := .blk (B.popA a (pushAll bs (B.peekA a .done)))) N F (fun _ => 1)
    (fun i hi => by
      obtain ⟨hil, hq⟩ := LW.sat q l i hi
      have hx : l.drop i = l[i] :: l.drop (i + 1) := List.drop_eq_getElem_cons hil
      refine ⟨?_, ?_⟩
      · show accSat q ((l.drop i).head?) = true
        rw [hx]; exact hq
      refine Run.reto (Run.blk _ (F i)) ?_
      have hGa : G i a = l[i] :: l.drop (i + 1) := by
        show (if a = a then l.drop i else _) = _; rw [if_pos rfl, hx]
      simp only [F, Blk.run, B.popA]
      rw [hGa]
      simp only [List.head?_cons, List.tail_cons]
      rw [run_pushAll bs hbs]
      simp only [B.peekA, Blk.run, Option.getD_some]
      refine Prod.ext ?_ ?_
      · simp [ha, Function.update_apply]
      · funext k
        simp only [G, Function.update_apply]
        by_cases hk : k = a
        · subst hk; simp [ha]
        · by_cases hk2 : k ∈ bs
          · simp only [hk, hk2, ite_false, ite_true, List.take_add_one, List.getElem?_eq_getElem hil,
              Option.toList_some, List.reverse_append, List.reverse_singleton,
              List.cons_append, List.nil_append]
          · simp [hk, hk2])
    (by
      show accSat q ((l.drop N).head?) = false
      rw [LW.drop_len]
      cases h : (l.dropWhile q).head? with
      | none => rfl
      | some x => simpa [accSat] using LW.head_not q l x h)
  have h1 : Run (.blk (B.peekA a .done) : BP n) (v, S) (F 0) 1 := by
    refine Run.reto (Run.blk _ _) ?_
    simp only [F, B.peekA, Blk.run, List.drop_zero, hG0, hl]
  have hdrop : l.drop N = l.dropWhile q := LW.drop_len q l
  have htk : l.take N = l.takeWhile q := LW.take_len q l
  refine Run.retime (Run.reto (Run.seq h1 key) ?_) ?_
  · simp only [F, G, hdrop, htk]
    show _ = (_, fun k => if k = a then (S a).dropWhile q
      else if k ∈ bs then ((S a).takeWhile q).reverse ++ S k else S k)
    rw [hl]
  · simp [N]; ring

/-- push a constant onto every stack of `bs`. -/
def pushAllC (bs : List (Fin n)) (x : Bool) (b : BB n) : BB n :=
  bs.foldr (fun k acc => B.pushC k x acc) b

theorem run_pushAllC (bs : List (Fin n)) (hbs : bs.Nodup) (x : Bool) (b : BB n) (v : Option Bool)
    (S : BS n) :
    Blk.run (pushAllC bs x b) (v, S) = Blk.run b (v, fun k => if k ∈ bs then x :: S k else S k) := by
  induction bs generalizing S with
  | nil => simp [pushAllC]
  | cons c bs ih =>
    rw [List.nodup_cons] at hbs
    show Blk.run (B.pushC c x (pushAllC bs x b)) (v, S) = _
    simp only [B.pushC, Blk.run]
    rw [ih hbs.2]
    congr 2
    funext k
    by_cases hk : k = c
    · subst hk; simp [hbs.1]
    · by_cases hk2 : k ∈ bs <;> simp [hk, hk2, Function.update_apply]

/-- The pair encoding of a bit list (as in `encodeNat`, without the terminator). -/
def pairs (xs : List Bool) : List Bool := xs.flatMap fun b => [true, b]

@[simp] theorem pairs_nil : pairs [] = [] := rfl
@[simp] theorem pairs_cons (b : Bool) (xs : List Bool) : pairs (b :: xs) = true :: b :: pairs xs := rfl
theorem pairs_append (xs ys : List Bool) : pairs (xs ++ ys) = pairs xs ++ pairs ys := by
  simp [pairs, List.flatMap_append]
@[simp] theorem length_pairs (xs : List Bool) : (pairs xs).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp [ih]; ring

/-- Move a pair-encoded token (pairs, then the terminator `false`) from `a`, pushing each pair
onto the stacks `bs` (so they receive the pairs of the reversed bit list); the terminator is dropped. -/
def movePairs (a : Fin n) (bs : List (Fin n)) : BP n :=
  .seq (.blk (B.peekA a .done))
    (.seq (.whil (accSat id) (.blk (B.popA a (B.popA a (pushAll bs (pushAllC bs true (B.peekA a .done)))))))
      (.blk (B.popA a (B.clr .done))))

theorem movePairs_run (a : Fin n) (bs : List (Fin n)) (ha : a ∉ bs) (hbs : bs.Nodup)
    (xs rest : List Bool) (v : Option Bool) (S : BS n) (hS : S a = pairs xs ++ false :: rest) :
    Run (movePairs a bs) (v, S)
      (none, fun k => if k = a then rest else if k ∈ bs then pairs xs.reverse ++ S k else S k)
      (2 * xs.length + 3) := by
  let G : ℕ → BS n := fun i k =>
    if k = a then pairs (xs.drop i) ++ false :: rest
    else if k ∈ bs then pairs (xs.take i).reverse ++ S k else S k
  let F : ℕ → Option Bool × BS n := fun i => ((pairs (xs.drop i) ++ false :: rest).head?, G i)
  have hG0 : G 0 = S := by
    funext k; by_cases hk : k = a
    · subst hk; simp [G, hS]
    · by_cases hk2 : k ∈ bs <;> simp [G, hk, hk2]
  have key := Run.whil_iter (c := accSat id)
    (body := .blk (B.popA a (B.popA a (pushAll bs (pushAllC bs true (B.peekA a .done))))))
    xs.length F (fun _ => 1)
    (fun i hi => by
      have hx : xs.drop i = xs[i] :: xs.drop (i + 1) := List.drop_eq_getElem_cons hi
      refine ⟨?_, ?_⟩
      · show accSat id ((pairs (xs.drop i) ++ false :: rest).head?) = true
        rw [hx]; rfl
      refine Run.reto (Run.blk _ (F i)) ?_
      have hGa : G i a = true :: xs[i] :: (pairs (xs.drop (i + 1)) ++ false :: rest) := by
        show (if a = a then pairs (xs.drop i) ++ false :: rest else _) = _
        rw [if_pos rfl, hx]; rfl
      simp only [F, Blk.run, B.popA]
      rw [hGa]
      simp only [List.head?_cons, List.tail_cons, Function.update_self]
      rw [run_pushAll bs hbs, run_pushAllC bs hbs]
      simp only [B.peekA, Blk.run, Option.getD_some]
      refine Prod.ext ?_ ?_
      · simp [ha, Function.update_apply]
      · funext k
        simp only [G, Function.update_apply]
        by_cases hk : k = a
        · subst hk; simp [ha]
        · by_cases hk2 : k ∈ bs
          · simp only [hk, hk2, ite_false, ite_true, List.take_add_one, List.getElem?_eq_getElem hi,
              Option.toList_some, List.reverse_append, List.reverse_singleton, List.singleton_append,
              pairs_cons, List.cons_append, List.nil_append]
          · simp [hk, hk2])
    (by show accSat id ((pairs (xs.drop xs.length) ++ false :: rest).head?) = false; simp [accSat])
  have h1 : Run (.blk (B.peekA a .done) : BP n) (v, S) (F 0) 1 := by
    refine Run.reto (Run.blk _ _) ?_
    simp only [F, B.peekA, Blk.run, List.drop_zero, hG0, hS]
  have h3 := Run.blk (B.popA a (B.clr .done) : BB n) (F xs.length)
  refine Run.retime (Run.reto (Run.seq h1 (Run.seq key h3)) ?_) ?_
  · simp only [F, Blk.run, B.popA, B.clr, List.drop_length, pairs_nil, List.nil_append]
    refine Prod.ext rfl ?_
    funext k
    simp only [G, Function.update_apply, List.drop_length, pairs_nil, List.nil_append,
      List.take_length]
    by_cases hk : k = a
    · subst hk; simp
    · simp [hk]
  · simp; ring

/-- Copy a pair-encoded token (with terminator) from the top of `a` onto `b`, using `t`
(which ends as it started). -/
def copyNat (a b t : Fin n) : BP n :=
  .seq (.blk (B.pushC t false .done))
    (.seq (movePairs a [t])
      (.seq (.blk (B.pushC a false (B.pushC b false .done))) (movePairs t [a, b])))

theorem copyNat_run (a b t : Fin n) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
    (xs rest : List Bool) (v : Option Bool) (S : BS n) (hS : S a = pairs xs ++ false :: rest) :
    Run (copyNat a b t) (v, S)
      (none, fun k => if k = b then pairs xs ++ false :: S b else S k)
      (4 * xs.length + 8) := by
  have h1 := Run.blk (B.pushC t false .done : BB n) (v, S)
  simp only [B.pushC, Blk.run] at h1
  have h2 := movePairs_run a [t] (by simpa using hat) (by simp) xs rest v
    (Function.update S t (false :: S t)) (by rw [Function.update_of_ne hat]; exact hS)
  set S2 : BS n := fun k => if k = a then rest else if k ∈ [t] then pairs xs.reverse ++
    Function.update S t (false :: S t) k else Function.update S t (false :: S t) k with hS2
  have h3 := Run.blk (B.pushC a false (B.pushC b false .done) : BB n) (none, S2)
  simp only [B.pushC, Blk.run] at h3
  have hS3 : (Function.update (Function.update S2 a (false :: S2 a)) b
      (false :: Function.update S2 a (false :: S2 a) b)) t = pairs xs.reverse ++ false :: S t := by
    simp [Function.update_apply, hS2, hat.symm, hbt.symm, Ne.symm hat]
  have h4 := movePairs_run t [a, b] (by simp [hat.symm, hbt.symm, Ne.symm hat, Ne.symm hbt])
    (by simp [hab]) xs.reverse (S t) none _ hS3
  refine Run.retime (Run.reto (Run.seq h1 (Run.seq h2 (Run.seq h3 h4))) ?_) ?_
  · refine Prod.ext rfl ?_
    funext k
    by_cases hkt : k = t
    · subst hkt; simp [Ne.symm hbt]
    · by_cases hka : k = a
      · subst hka; simp [hS2, Function.update_apply, hab, hat, hS]
      · by_cases hkb : k = b
        · subst hkb; simp [hS2, Function.update_apply, hab, hbt, Ne.symm hab]
        · simp [hS2, Function.update_apply, hka, hkb, hkt]
  · simp; ring

end TMC
