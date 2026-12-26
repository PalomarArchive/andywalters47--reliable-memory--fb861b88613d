module

public import Race.Group

/-! §20.3. One requested coin, with the bias as a parameter: the project's `lane_toss`, `two_prices` and
`slot_funds`, copied by `makemany.py` with 1/4096 replaced by any common bound ε. -/

@[expose] public section

namespace Gacs.Paper.Lift21.Many
open MeasureTheory Eleven SelfOrg
open scoped Classical ENNReal
noncomputable section


section
open Seven (Condition Selector filtration region covers tossed)
variable {b : Bottom} {c : ℝ} (m : Trial b c) (u : Orbit b)
    (n : ℕ) (j : Bool) (x : ℤ) (a : Time)

/-- A physical wrong-or-random observation is one letter at its own site. -/
theorem bottom_lane {ε : ℝ} (h : ∀ k, bias b.plan.R m.η k ≤ ε) :
    tossed m.matrix (atSite b.plan 0 x a) ticket (ENNReal.ofReal (1/2+ε)) (compEvent u m 0 (.rand j) x a) := by
  have le : ENNReal.ofReal (1/2+m.η) ≤ ENNReal.ofReal (1/2+ε) := by
    have z := h 0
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
theorem lane_toss {ε : ℝ} (h : ∀ k, bias b.plan.R m.η k ≤ ε) (p : Funded u m) (d : Sources u m) :
    ∀ x a, ∃ E F, tossed m.matrix (atSite b.plan n x a) ticket (ENNReal.ofReal (1/2+ε)) E ∧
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
    have one : ∀ k, tossed m.matrix (R k) ticket (ENNReal.ofReal (1/2+ε)) (on E k) := by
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
theorem two_prices {ε : ℝ} (h : ∀ k, bias b.plan.R m.η k ≤ ε) (p : Funded u m) (d : Sources u m)
    (k : Condition Request) :
    ∃ E F, tossed m.matrix (innerPart b.plan n k) ticket (ENNReal.ofReal (1/2+ε)) E ∧
      covers m.matrix (region k.2) F (ENNReal.ofReal ε) ∧ adverse m u n k ⊆ E ∪ F := by
  by_cases v : ∃ j x a, k = (.test (j,x,a),future b.plan n x a)
  · obtain ⟨j,x,a,rfl⟩ := v
    have s : adverse m u n (.test (j,x,a),future b.plan n x a) ⊆
        compEvent u m n (.rand j) x a := by
      rintro w ⟨l,y,z,e,f⟩
      cases e
      exact f
    obtain ⟨_,_,y,z,r⟩ := lane_toss m u n j h p d x a
    exact ⟨_,_,y,Seven.monotone z Set.Subset.rfl Set.Subset.rfl
      (ENNReal.ofReal_le_ofReal (h n)),s.trans r⟩
  · refine ⟨∅,∅,Seven.no_toss _,Seven.impossible _ _ _,?_⟩
    rintro w ⟨j,x,a,e,_⟩
    exact False.elim (v ⟨j,x,a,e⟩)

end
section
open Seven (Process Paths Condition Budget covers region allocated pays)
variable {b : Bottom} {c : ℝ} (m : Trial b c) (u : Orbit b) (n : ℕ)
    {V : Seven.Region} {J : Seven.Interval} (S : Pick b J)

/-- For one stopped observation, a real failure has a unit
witness in either its primary bit or its workspace correction. -/
theorem slot_funds {ε : ℝ} (h : ∀ k, bias b.plan.R m.η k ≤ ε) (p : Funded u m) (d : Sources u m)
    (fits : ∀ w, whereSpent S w ⊆ V) :
    ∃ M B, Seven.Toss m.matrix V (primary n S) ticket (ENNReal.ofReal (1/2+ε)) M ∧
      Budget m.matrix V (ENNReal.ofReal ε) B ∧ allocated B (whereSpent S) ∧
      ∃ t : ℕ, ∀ k ≥ t, ∀ w ∈ selected m u n S, 1 ≤ M k w ∨ 1 ≤ B k w := by
  choose E F a g r using two_prices m u n h p d
  obtain ⟨M,am,t,y⟩ := Seven.toss_chosen S a (fun _ _ i => i.1) fits
  obtain ⟨B,ab,cb,v,l⟩ := activated_part m S (R := fun k => region k.2)
    g (fun _ => Set.Subset.rfl) fits
  refine ⟨M,B,am,ab,cb,max t v,?_⟩
  intro k o w e
  exact (r _ e).imp (y k ((le_max_left _ _).trans o) w) (l k ((le_max_right _ _).trans o) w)

end
end
end Gacs.Paper.Lift21.Many
#print axioms Gacs.Paper.Lift21.Many.slot_funds
