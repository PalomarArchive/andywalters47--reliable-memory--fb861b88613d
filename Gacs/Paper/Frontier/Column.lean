module

public import Gacs.Paper.Frontier.Toll
public import Gacs.Paper.S17.RepairInterval

/-! G → §20.2. Assemble the lower dwell witness from actual switch dates in one protected column. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

namespace Stage
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {r t u v : Time}

/-- No trace is given here. Every step goes to a genuine switch.
Its source may be a sample strictly inside a dwell. -/
structure Tick (j : Stage p d) (a b : Event) : Prop where
  upright : vertical j.A a b
  atEnd : switch j.h b.x b.t
  dwell : charged j.A a b
  zero : excess (ageAt j.A a) (ageAt j.A b) (timerAt j.A j.c.wait a)
    (timerAt j.A j.c.wait b) = 0
  growth : ((ageAt j.A b).val:ℤ)-(ageAt j.A a).val ≤ ageStep j.A a b

/-- Body cleanliness and direct dwell charge are consequences of
the guard at dates along the run. The cold read supplies the price. -/
theorem tick (run : MemberRun j.A x u v) (step : Seven.nextSwitch j.h x u v)
    (ice : (j.A.F (j.h x u)).frozen.val = 0) : Tick j ⟨x,u⟩ ⟨x,v⟩ := by
  have pay := cold_step run step ice
  refine ⟨⟨rfl,step.1,run.active ⟨le_rfl,run.first⟩,?_,?_⟩,step.2.1,
    test_charge _ j.ground.tests ?_,pay.1,pay.2⟩
  · intro z hz t ht harm
    have h : 0 < j.M.P.upper := j.M.P.pos.trans_le j.M.P.ordered
    have clear := run.tests t ht t le_rfl le_self_add
    apply clear t ⟨lt_add_of_pos_right _ (show 0 < 2*j.M.P.upper by positivity),le_self_add⟩
    change x ≤ z ∧ z < x+j.M.B at hz
    refine ⟨z,Ten.in_I.mpr ?_,harm⟩
    change 10*x-31*j.M.B ≤ 10*z ∧ 10*z < 10*x+41*j.M.B
    omega
  · intro t ht sw
    exact ht.2.not_ge (step.2.2 _ ht.1 sw)
  · intro _
    exact ⟨(j.ground.letters _ (run.active ⟨le_rfl,run.first⟩)).1,
      own_guard _ (run.tests _ ⟨run.first,le_rfl⟩)⟩

namespace Tick
variable {a b : Event} {ps : List Event}

/-- Transfer links require a full nonzero pitch. -/
theorem no_transfer (h : Tick j a b) : ¬transfers j.A a b := by
  intro g
  have v : |a.x-b.x| = j.M.B := g.elim (fun x => (parent_link _ _ _ x).2.1)
    (fun x => (germ_data _ x).2.1)
  rw [h.upright.1,sub_self,abs_zero] at v
  have w := j.M.width
  omega

/-- Only the initial interval can be partial. -/
theorem count (q : Chain (Tick j) a ps b) :
    Fifteen.missed j.A a ps ≤ 1 ∧ (switch j.h a.x a.t → Fifteen.missed j.A a ps = 0) := by
  induction q with
  | nil => exact ⟨Nat.zero_le _,fun _ => rfl⟩
  | @step a i b xs k _ ih =>
    simp only [Fifteen.missed,ih.2 k.atEnd,add_zero]
    refine ⟨by split <;> omega,fun s => ?_⟩
    exact ite_eq_left (show slowStep j.A a i from .inl (.inl ⟨k.upright,s,k.atEnd⟩))

/-- Sum the ordinary growth lower bound without discarding a possible
crossing of the last age. No exceptional timer charge is needed. -/
theorem total (q : Chain (Tick j) a ps b) :
    extra j.A j.c.wait a ps = 0 ∧
    ((ageAt j.A b).val:ℤ)-(ageAt j.A a).val ≤ ageProgress j.A a ps := by
  induction q with
  | nil => exact ⟨rfl,by rw [ageProgress,sub_self]⟩
  | step k _ ih =>
    simp only [Fifteen.extra,k.zero,ih.1,Fifteen.ageProgress]
    exact ⟨trivial,by linarith only [k.growth,ih.2]⟩

end Tick


/-- The least switch that could lack a path already has its incoming
step. If the preceding switch is too early, clip the first edge at
the chosen sample. This is the only possible missed dwell. -/
theorem to_switch (run : MemberRun j.A x u v)
    (free : ∀ t ∈ Set.Ico u v, (j.A.F (j.h x t)).frozen.val = 0)
    (endAt : switch j.h x v) :
    ∃ ps, Chain (Tick j) ⟨x,u⟩ ps ⟨x,v⟩ := by
  let done (w : Time) := ∃ xs, Chain (Tick j) ⟨x,u⟩ xs ⟨x,w⟩
  have base : done u := ⟨[],.nil _⟩
  by_contra no
  have uv : u < v := run.first.lt_of_ne (by rintro rfl; exact no base)
  let bad := {b | u < b ∧ b ≤ v ∧ switch j.h x b ∧ ¬done b}
  have small : bad.Finite := (j.ground.regular.finite x v).subset
    (fun _ d => ⟨d.2.1,d.2.2.1⟩)
  have ne : small.toFinset.Nonempty := ⟨v,small.mem_toFinset.mpr ⟨uv,le_rfl,endAt,no⟩⟩
  let b := small.toFinset.min' ne
  obtain ⟨ub,bv,seen,absent⟩ : b ∈ bad := small.mem_toFinset.mp (Finset.min'_mem _ _)
  obtain ⟨a,sw,step,_⟩ := Thirteen.prior j.ground.regular.finite (zero_le.trans_lt ub) seen
  have pred : done (max u a) := by
    rcases le_or_gt a u with h|h
    · rwa [max_eq_left h]
    rw [max_eq_right h.le]
    by_contra k
    exact step.1.not_ge (Finset.min'_le _ _ (small.mem_toFinset.mpr
      ⟨h,step.1.le.trans bv,sw,k⟩))
  obtain ⟨ls,path⟩ := pred
  have span := max_lt ub step.1
  have nxt : Seven.nextSwitch j.h x (max u a) b :=
    ⟨span,seen,fun _ h => step.2.2 _ ((le_max_right _ _).trans_lt h)⟩
  have w := tick (run.during (le_max_left _ _) span.le bv) nxt
    (free _ ⟨le_max_left _ _,span.trans_le bv⟩)
  exact absent ⟨_,Fifteen.join path (.step w (.nil _))⟩

/-- One vertical trace discharges all the separate Fast checks. -/
theorem duration {a b : Time} (first : a ≤ u) (last : v ≤ b)
    (run : MemberRun j.A x u v)
    (free : ∀ t ∈ Set.Ico u v, (j.A.F (j.h x t)).frozen.val = 0)
    (endAt : switch j.h x v)
    (low : (j.A.F (j.h x u)).age.val ≤ j.s.Q)
    (high : j.s.U ≤ (j.A.F (j.h x v)).age.val + j.s.Q) :
    Nonempty (Fast j.r j.h j.c j.M a b) := by
  obtain ⟨ps,q⟩ := to_switch run free endAt
  obtain ⟨zero,amount⟩ := Tick.total q
  refine ⟨⟨⟨x,u⟩,⟨x,v⟩,ps,first,last,
    ⟨Fifteen.weaken q (fun _ _ k => .inl (.inl k.upright)),(Tick.count q).1.trans (by omega)⟩,
    Fifteen.weaken q (fun _ _ k => k.dwell),
    Fifteen.weaken q (fun _ _ k => k.no_transfer),?_,?_⟩⟩
  · change ((j.A.F (j.h x v)).age.val:ℤ)-(j.A.F (j.h x u)).age.val ≤ _ at amount
    change (j.s.U:ℤ) ≤ ageProgress j.A ⟨x,u⟩ ps + 2*j.s.Q
    omega
  change 2 * extra j.A j.c.wait ⟨x,u⟩ ps ≤ _
  exact (congrArg (2 * ·) zero).le.trans (Nat.zero_le _)


end Stage
end
end Gacs.Paper.Frontier
