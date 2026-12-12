import PEqualNP.TMC.Lib
import PEqualNP.TMC.Wrap

/-! Milestone 2: the hub row shape 7cff1765ee7f, proved with TMC. -/

namespace TMC
open Prog

namespace D2

def mk (s0 s1 s2 s3 : List Bool) : BS 4 := ![s0, s1, s2, s3]

theorem mk_ext {S : BS 4} {s0 s1 s2 s3 : List Bool} (h0 : S 0 = s0) (h1 : S 1 = s1) (h2 : S 2 = s2)
    (h3 : S 3 = s3) : S = mk s0 s1 s2 s3 := by
  funext k; fin_cases k <;> simp [mk, h0, h1, h2, h3]

@[simp] theorem mk0 (a b c d : List Bool) : mk a b c d 0 = a := rfl
@[simp] theorem mk1 (a b c d : List Bool) : mk a b c d 1 = b := rfl
@[simp] theorem mk2 (a b c d : List Bool) : mk a b c d 2 = c := rfl
@[simp] theorem mk3 (a b c d : List Bool) : mk a b c d 3 = d := rfl

/-- The compare loop body: pop the counter (2) and the input (0); flag (3) if the input ran out. -/
def cmpBody : BB 4 :=
  B.popA 2 (B.popA 0 (.branch full (B.peekA 2 .done) (B.pushC 3 true (B.clr .done))))

def cmp : BP 4 := .seq (.blk (B.peekA 2 .done)) (.whil full (.blk cmpBody))

theorem cmp_le (T r : List Bool) (h : T.length ≤ r.length) (v : Option Bool) :
    Run cmp (v, mk r [] T []) (none, mk (r.drop T.length) [] [] []) (2 * T.length + 2) := by
  let a := T.length
  let F : ℕ → Option Bool × BS 4 := fun i => ((T.drop i).head?, mk (r.drop i) [] (T.drop i) [])
  have key := Run.whil_iter (c := full) (body := .blk cmpBody) a F (fun _ => 1)
    (fun i hi => by
      have hiT : i < T.length := hi
      have hir : i < r.length := by omega
      refine ⟨?_, ?_⟩
      · show full ((T.drop i).head?) = true
        rw [List.drop_eq_getElem_cons hiT]; rfl
      refine Run.reto (Run.blk _ (F i)) ?_
      simp only [F, cmpBody, Blk.run, B.popA, B.peekA, mk2, mk0]
      rw [List.drop_eq_getElem_cons hiT, List.drop_eq_getElem_cons hir]
      simp only [List.head?_cons, List.tail_cons]
      refine Prod.ext ?_ (mk_ext ?_ ?_ ?_ ?_) <;> simp [Function.update_apply, mk, hir, hiT, full])
    (by show full ((T.drop a).head?) = false; simp [a, full])
  have h1 : Run (.blk (B.peekA 2 .done) : BP 4) (v, mk r [] T []) (F 0) 1 := by
    refine Run.reto (Run.blk _ _) ?_; simp [F, B.peekA, Blk.run, List.head?_eq_getElem?]
  refine Run.retime (Run.reto (Run.seq h1 key) ?_) ?_
  · simp [F, a]
  · simp [a]; ring

theorem cmp_gt (T r : List Bool) (h : r.length < T.length) (v : Option Bool) :
    Run cmp (v, mk r [] T []) (none, mk [] [] (T.drop (r.length + 1)) [true])
      (2 * (r.length + 1) + 2) := by
  let b := r.length
  let F : ℕ → Option Bool × BS 4 := fun i =>
    if i ≤ b then ((T.drop i).head?, mk (r.drop i) [] (T.drop i) [])
    else (none, mk [] [] (T.drop i) [true])
  have key := Run.whil_iter (c := full) (body := .blk cmpBody) (b + 1) F (fun _ => 1)
    (fun i hi => by
      have hib : i ≤ b := by omega
      have hiT : i < T.length := by omega
      have hF : F i = ((T.drop i).head?, mk (r.drop i) [] (T.drop i) []) := by simp [F, hib]
      refine ⟨?_, ?_⟩
      · rw [hF]; show full ((T.drop i).head?) = true
        rw [List.drop_eq_getElem_cons hiT]; rfl
      refine Run.reto (Run.blk _ (F i)) ?_
      rw [hF]
      simp only [cmpBody, Blk.run, B.popA, B.peekA, B.pushC, B.clr, mk2, mk0]
      rw [List.drop_eq_getElem_cons hiT]
      simp only [List.head?_cons, List.tail_cons]
      by_cases hir : i < r.length
      · have hF' : F (i + 1) = ((T.drop (i + 1)).head?, mk (r.drop (i + 1)) [] (T.drop (i + 1)) []) := by
          simp [F, b]; omega
        rw [hF']
        refine Prod.ext ?_ (mk_ext ?_ ?_ ?_ ?_) <;> simp [Function.update_apply, mk, hir, hiT, full]
      · have hF' : F (i + 1) = (none, mk [] [] (T.drop (i + 1)) [true]) := by
          simp [F, b]; omega
        have hr0 : r.drop i = [] := List.drop_eq_nil_of_le (by omega)
        have hr1 : r.drop (i + 1) = [] := List.drop_eq_nil_of_le (by omega)
        rw [hF']
        refine Prod.ext ?_ (mk_ext ?_ ?_ ?_ ?_) <;>
          simp [Function.update_apply, mk, full, B.pushC, B.clr, Blk.run, hir, hr0, hr1])
    (by simp [F, full])
  have h1 : Run (.blk (B.peekA 2 .done) : BP 4) (v, mk r [] T []) (F 0) 1 := by
    refine Run.reto (Run.blk _ _) ?_; simp [F, B.peekA, Blk.run, List.head?_eq_getElem?]
  refine Run.retime (Run.reto (Run.seq h1 key) ?_) ?_
  · simp [F, b]
  · simp [b]; ring

def outB : BB 4 := B.peekA 3 (.branch full (B.pushC 1 false .done) (B.pushC 1 true .done))

def prog : BP 4 :=
  .seq (moveWhile 0 id [2]) (.seq (.blk (B.popA 0 .done)) (.seq cmp (.seq (moveTo 0 [])
    (.seq (moveTo 2 []) (.seq (.blk outB) (.seq (moveTo 3 []) (.blk (B.clr .done))))))))

theorem initS_mk0 (s : List Bool) : Prog.initS (Γ := fun _ : Fin 4 => Bool) 0 s = mk s [] [] [] := by
  funext k; fin_cases k <;> simp [Prog.initS, mk]

theorem initS_mk1 (s : List Bool) : Prog.initS (Γ := fun _ : Fin 4 => Bool) 1 s = mk [] s [] [] := by
  funext k; fin_cases k <;> simp [Prog.initS, mk]

theorem tail_run (x y z w : List Bool) (v : Option Bool) :
    ∃ t, t ≤ 2 * x.length + 2 * z.length + 2 * w.length + 8 ∧
    Run (.seq (moveTo 0 []) (.seq (moveTo 2 []) (.seq (.blk outB) (.seq (moveTo 3 [])
      (.blk (B.clr .done))))) : BP 4) (v, mk x [] z w)
      (none, mk [] [decide (w = [])] [] []) t := by
  have h1 := moveTo_run (0 : Fin 4) [] (by simp) (by simp) v (mk x [] z w)
  have h2 := moveTo_run (2 : Fin 4) [] (by simp) (by simp) none (mk [] [] z w)
  have e1 : moveToS (0 : Fin 4) [] (mk x [] z w) = mk [] [] z w := by
    apply mk_ext <;> simp [moveToS]
  have e2 : moveToS (2 : Fin 4) [] (mk [] [] z w) = mk [] [] [] w := by
    apply mk_ext <;> simp [moveToS]
  rw [e1] at h1; rw [e2] at h2
  have h3 := Run.blk (outB : BB 4) (none, mk [] [] [] w)
  have h4 := moveTo_run (3 : Fin 4) [] (by simp) (by simp)
    (Blk.run outB (none, mk [] [] [] w)).1 (Blk.run outB (none, mk [] [] [] w)).2
  have h5 := Run.blk (B.clr .done : BB 4) (none, moveToS 3 [] (Blk.run outB (none, mk [] [] [] w)).2)
  refine ⟨_, ?_, Run.seq h1 (Run.seq h2 (Run.seq h3 (Run.seq h4 (Run.reto h5 ?_))))⟩
  · cases w <;> simp [outB, Blk.run, B.peekA, B.pushC, mk, full] <;> omega
  · refine Prod.ext rfl (mk_ext ?_ ?_ ?_ ?_) <;>
      cases w <;> simp [outB, Blk.run, B.peekA, B.pushC, B.clr, mk, full, moveToS, Function.update_apply]

/-- Milestone 2: the statement of hub row 7cff1765ee7f. -/
theorem row_7cff : ∃ c : ℕ, PEqualNP.Library.ComputableInTime (fun x : List Bool ↦ x) (fun x : List Bool ↦ x)
    (fun s : List Bool ↦ [decide ((s.takeWhile id).length ≤ ((s.dropWhile id).drop 1).length)])
    (fun m ↦ c * (m + 1) * (m + 1)) := by
  refine ⟨20, computableInTime (Γ := fun _ : Fin 4 => Bool) (σ := Option Bool) _ _ _ prog 0 1 none
    (Equiv.refl _) (Equiv.refl _) _ (fun s => ?_)⟩
  simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id, List.map_id', initS_mk0, initS_mk1]
  set d := s.dropWhile id with hd
  set T := (s.takeWhile id).reverse with hT
  have hlen : (s.takeWhile id).length + d.length = s.length := by
    rw [hd, ← List.length_append, List.takeWhile_append_dropWhile]
  have h1 := moveWhile_run (0 : Fin 4) id [2] (by simp) (by simp) none (mk s [] [] [])
  have e1 : moveWhileS (0 : Fin 4) id [2] (mk s [] [] []) = mk d [] T [] := by
    apply mk_ext <;> simp [moveWhileS, hd, hT]
  rw [e1] at h1
  simp only [mk0] at h1
  have h2 := Run.blk (B.popA 0 .done : BB 4) ((s.dropWhile id).head?, mk d [] T [])
  have e2 : Blk.run (B.popA 0 .done : BB 4) ((s.dropWhile id).head?, mk d [] T []) =
      (d.head?, mk (d.drop 1) [] T []) := by
    refine Prod.ext rfl (mk_ext ?_ ?_ ?_ ?_) <;> simp [B.popA, Blk.run, Function.update_apply, mk, List.drop_one]
  rw [e2] at h2
  have hTl : T.length = (s.takeWhile id).length := by simp [hT]
  by_cases hc : T.length ≤ (d.drop 1).length
  · have h3 := cmp_le T (d.drop 1) hc d.head?
    obtain ⟨t4, ht4, h4⟩ := tail_run ((d.drop 1).drop T.length) [] [] [] none
    refine ⟨_, ?_, Run.seq h1 (Run.seq h2 (Run.seq h3 (Run.reto h4 ?_)))⟩
    · simp only [List.length_drop, List.length_nil] at ht4
      have hsq : s.length + 1 ≤ (s.length + 1) * (s.length + 1) := Nat.le_mul_self _
      have : T.length ≤ s.length := by omega
      have : d.length - 1 - T.length ≤ s.length := by omega
      nlinarith
    · have hc' : T.length ≤ d.length - 1 := by simpa using hc
      simp [hc', ← hTl]
  · push_neg at hc
    have h3 := cmp_gt T (d.drop 1) hc d.head?
    obtain ⟨t4, ht4, h4⟩ := tail_run [] [] (T.drop ((d.drop 1).length + 1)) [true] none
    refine ⟨_, ?_, Run.seq h1 (Run.seq h2 (Run.seq h3 (Run.reto h4 ?_)))⟩
    · simp only [List.length_drop, List.length_nil, List.length_singleton] at ht4
      have hsq : s.length + 1 ≤ (s.length + 1) * (s.length + 1) := Nat.le_mul_self _
      have : T.length ≤ s.length := by omega
      have : T.length - (d.length - 1 + 1) ≤ s.length := by omega
      have : d.length - 1 ≤ s.length := by omega
      nlinarith
    · have hc' : ¬ T.length ≤ d.length - 1 := by simp at hc; omega
      simp [hc', ← hTl]

end D2
end TMC

#print axioms TMC.D2.row_7cff
