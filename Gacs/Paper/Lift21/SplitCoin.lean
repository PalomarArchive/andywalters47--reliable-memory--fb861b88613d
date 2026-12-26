module

public import Gacs.Paper.Lift21.Focus

/-! D → C, 21.11 for adjacent challengers. Recover disjoint primary budgets from E’s actual lower copy. Do not assume neighboring simulated workspaces to be independent. -/

@[expose] public section

namespace Gacs.Paper.Lift21

open MeasureTheory Eleven SelfOrg
open scoped Classical ENNReal
noncomputable section

open Seven (Condition Selector filtration region covers tossed)
variable {b : Bottom} {c : ℝ} (m : Trial b c) (u : Orbit b)
    (n : ℕ) (j : Bool) (x : ℤ) (a : Time)

/-- The accumulated error stays below the small extra charge at every height. -/
theorem small_bias (h : Ready b.plan) (n : ℕ) : bias b.plan.R m.η n ≤ 1/4096 := by
  have r : (64:ℝ) ≤ b.plan.R := by exact_mod_cast
    (le_trans (by decide : 64 ≤ 2*SelfOrg.cost) h.large)
  have f : 1/(b.plan.R:ℝ)^2 ≤ 1/4096 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  exact (bias_tiny b.plan.large m.pos (below m) n).2.le.trans f

/-- A physical wrong-or-random observation is one letter at its own site. -/
theorem bottom_lane (h : Ready b.plan) :
    tossed m.matrix (atSite b.plan 0 x a) ticket coin (compEvent u m 0 (.rand j) x a) := by
  have le : ENNReal.ofReal (1/2+m.η) ≤ coin := by
    have z := small_bias m h 0
    simp only [bias,Finset.range_zero,Finset.sum_empty,add_zero] at z
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have mem : (x,((Seven.attempt a:ℕ):Time)+1) ∈ atSite b.plan 0 x a := by
    have i := Ten.coin_inside x a
    have t := Ten.coin_subset x a i
    refine ⟨⟨t.1,i.2.1,?_⟩,rfl⟩
    change _ ≤ a+3*(upper b.plan.R 0:Time)
    exact le_trans i.2.2 (add_le_add_right (by norm_num [upper]) a)
  refine (Seven.one_toss (S := Seven.wrongOr b.tr j) mem
    (fun r => (Seven.sides m.near r j).1.trans le)
    (fun r => (Seven.sides m.near r j).2.trans le)).widen Set.Subset.rfl ?_
  intro w h
  exact Or.inr ((Ten.coin_iff b.marked j).mp (physical_coin u m j x a h)).2

/-- At every height a random observation is decided by one physical letter,
found by following the copies down, up to errors in the work areas. -/
theorem lane_toss (h : Ready b.plan) (p : Funded u m) (d : Sources u m) :
    ∀ x a, ∃ E F, tossed m.matrix (atSite b.plan n x a) ticket coin E ∧
      covers m.matrix (region (future b.plan n x a)) F
        (ENNReal.ofReal (bias b.plan.R m.η n)) ∧
        compEvent u m n (.rand j) x a ⊆ E ∪ F := by
  induction n with
  | zero =>
    intro x a
    exact ⟨_,∅,bottom_lane m u j x a h,Seven.impossible _ _ _,Set.subset_union_left⟩
  | succ n ih =>
    intro x a
    obtain ⟨g,⟨s⟩⟩ := d n x a
    choose E F tE cF sub using ih x
    let V := atSite b.plan (n+1) x a
    let R : Condition Time → Seven.Region := fun k => {z | z ∈ region k.2 ∧ z.1 ∈ lane b.plan n x}
    let on (G : Time → Set (Sample b)) (k : Condition Time) : Set (Sample b) :=
      {w | ∃ t, k = (.test t,future b.plan n x t) ∧ w ∈ G t}
    have none (G) (k : Condition Time) (e : ¬∃ t, k = (.test t,future b.plan n x t)) :
        on G k = ∅ := Set.eq_empty_of_forall_notMem fun _ z => e ⟨_,z.choose_spec.1⟩
    have pick (G) (t : Time) : on G (.test t,future b.plan n x t) ⊆ G t := by
      rintro w ⟨r,e,z⟩
      have i : t = r := Seven.Kind.test.inj (congrArg Prod.fst e)
      rwa [i]
    have one : ∀ k, tossed m.matrix (R k) ticket coin (on E k) := by
      intro k
      by_cases e : ∃ t, k = (.test t,future b.plan n x t)
      · obtain ⟨t,rfl⟩ := e
        exact (tE t).widen Set.Subset.rfl (pick E t)
      · rw [none E k e]
        exact Seven.no_toss _
    have two : ∀ k : Condition Time, covers m.matrix (region k.2) (on F k)
        (ENNReal.ofReal (bias b.plan.R m.η n)) := by
      intro k
      by_cases e : ∃ t, k = (.test t,future b.plan n x t)
      · obtain ⟨t,rfl⟩ := e
        exact Seven.monotone (cF t) Set.Subset.rfl (pick F t) le_rfl
      · rw [none F k e]
        exact Seven.impossible _ _ _
    obtain ⟨K,tK,pay⟩ := Seven.toss_chosen (trim s.choose V) one (fun _ _ z => z.1)
      (trim_fit s.choose V)
    have low := one_choice (trim s.choose V) two (trim_fit s.choose V)
    have sum : ENNReal.ofReal (bias b.plan.R m.η n) + ENNReal.ofReal (workError b.plan.R m.η n) =
        ENNReal.ofReal (bias b.plan.R m.η (n+1)) := by
      rw [bias_step,ENNReal.ofReal_add (bias_tiny b.plan.large m.pos (below m) n).1
        (positive b.plan.large m.pos n).2.1.le]
    refine ⟨_,_,⟨K,tK.mono Set.Subset.rfl fun w _ z => trim_fit s.choose V w z.1,pay⟩,
      Seven.monotone (Seven.either low (work_paid m n x a g))
        (Set.union_subset (fun _ z => z.1) Set.Subset.rfl) Set.Subset.rfl sum.le,?_⟩
    rintro w ⟨init,clean,r,t,pair,pres,coin⟩
    by_cases e : w ∈ hitWork b n g.locations
    · exact Or.inr (Or.inr e)
    obtain ⟨τ,y,z,choice,⟨strict,pair',pres'⟩,id⟩ :=
      s.copy w init (p.history w init n) e r t ⟨clean,pair,pres⟩
    have l := s.fits w
    rw [choice] at l
    have fit : region (s.choose.choose w).2 ⊆ V := by
      rw [choice]
      exact lower_inside b.plan n x a l
    have k : (trim s.choose V).choose w = s.choose.choose w := ite_eq_left fit
    have q : w ∈ compEvent u m n (.rand j) x τ :=
      ⟨init,strict,y,z,pair',pres',id.symm.trans coin⟩
    rcases sub τ q with v | v
    · exact Or.inl ⟨τ,k.trans choice,v⟩
    · exact Or.inr (Or.inl ⟨τ,k.trans choice,v⟩)

/-- Each admissible request is backed by a primary reserve and
a small correction. Invalid or absent requests have no event. -/
theorem two_prices (h : Ready b.plan) (p : Funded u m) (d : Sources u m)
    (k : Condition Request) :
    ∃ E F, tossed m.matrix (innerPart b.plan n k) ticket coin E ∧
      covers m.matrix (region k.2) F extra ∧ adverse m u n k ⊆ E ∪ F := by
  by_cases v : ∃ j x a, k = (.test (j,x,a),future b.plan n x a)
  · obtain ⟨j,x,a,rfl⟩ := v
    have s : adverse m u n (.test (j,x,a),future b.plan n x a) ⊆
        compEvent u m n (.rand j) x a := by
      rintro w ⟨l,y,z,e,f⟩
      cases e
      exact f
    obtain ⟨_,_,y,z,r⟩ := lane_toss m u n j h p d x a
    exact ⟨_,_,y,Seven.monotone z Set.Subset.rfl Set.Subset.rfl
      (ENNReal.ofReal_le_ofReal (small_bias m h n)),s.trans r⟩
  · refine ⟨∅,∅,Seven.no_toss _,Seven.impossible _ _ _,?_⟩
    rintro w ⟨j,x,a,e,_⟩
    exact False.elim (v ⟨j,x,a,e⟩)

end
end Gacs.Paper.Lift21
