module

public import Mine.RefillQuick
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! The fall-back of a chain that has run out. Every member behind it has a higher neighbour, so it is
already marked. Once its front neighbour is gone, the mark stays and the kill clock runs. No bound on
its load, mark timer or age at birth is needed. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {z a t u w : Time}

/-- A mark survives as long as every read finds the member open. -/
theorem mark_stays (run : MemberRun j.A x u t)
    (bare : ∀ w r, PhysicalRead j.A x w r → r ∈ Set.Ioc u t → anyExposed (readAt j.fields x w))
    (hot : (j.fields.repair (j.h x u)).decaying = true) :
    (j.fields.repair (j.h x t)).decaying = true := by
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite x x run.first
  have all (i : ℕ) (h : i ≤ g.n) : (j.fields.repair (j.h x (g.date i))).decaying = true := by
    induction i with
    | zero => rw [g.first]; exact hot
    | succ i ih =>
      have o := ih (Nat.le_of_succ_le h)
      by_cases eq : j.h x (g.date (i+1)) = j.h x (g.date i)
      · rw [eq]; exact o
      obtain ⟨w,hit,agree,mark⟩ := repair_step g run h eq
      have strict : u < g.date (i+1) :=
        g.first.symm.trans_lt (g.strict 0 (i+1) (Nat.succ_pos i) h)
      have out := bare w _ hit ⟨strict,(g.point h).2.1⟩
      rw [←agree] at o
      have m := congrArg Prod.fst mark
      simp only at m
      rw [←m]
      have c : (readAt j.fields x w).center.decaying = true := o
      exact keep_mark _ _ (.inl out) c
  have fin := all g.n le_rfl
  rwa [g.last] at fin

/-- A member marked at u, with one side unlinked since z and z+H ≤ u, is dead before u+266 dwells. -/
theorem marked_falls {side : Bool} (f : funded j.s) (run : MemberRun j.A x a t) (az : a ≤ z)
    (zu : z+j.s.high ≤ u) (ule : u ≤ t)
    (inner : ¬endCell side (j.markAt x t).toHead)
    (gap : ∀ w ∈ Set.Icc z t, ¬Gap15.neighborsAt j.A x side w)
    (hot : (j.fields.repair (j.h x u)).decaying = true) :
    t < u+266*j.s.high := by
  by_contra! ut
  have au : a ≤ u := az.trans (le_self_add.trans zu)
  have ends (w) (h : w ∈ Set.Icc a t) : ¬endCell side (j.markAt x w).toHead := by
    unfold endCell index at inner ⊢
    rw [j.stored f run h.1 h.2,←j.stored f run run.first le_rfl]
    exact inner
  have marked (i) (ui : u ≤ i) (it : i ≤ t) : (j.fields.repair (j.h x i)).decaying = true := by
    refine mark_stays (run.during au ui it) ?_ hot
    intro w r hit date
    have zw : z ≤ w := by
      have h : z+j.s.high < w+j.s.high := zu.trans_lt (date.1.trans hit.short)
      exact (lt_of_add_lt_add_right h).le
    have wt : w ≤ t := hit.before.le.trans (date.2.trans it)
    have m : (j.A.F (j.A.h x w)).kind = .member := run.live w ⟨az.trans zw,wt⟩
    exact ⟨side,(member_exposed _ _ m).mpr
      ⟨fun q => gap w ⟨zw,wt⟩ (read_link q),ends w ⟨az.trans zw,wt⟩⟩⟩
  refine (actualPurge j).paid (run.during au ule le_rfl).run
    (fun i l h => run.active ⟨au.trans l,h⟩) ut ?_
  intro i y l h act live
  have zi : z ≤ i := le_self_add.trans (zu.trans l)
  have m : (j.A.F (j.A.h x i)).kind = .member := run.live i ⟨au.trans l,h⟩
  have alive : (j.A.F (j.A.h x i)).kind.live := by rw [m]; trivial
  refine (j.physical (atTime j.A.h i) x y act).countdown alive live
    (.inr (.inr (.inr (.inl ⟨marked i l h,side,alive,?_,?_⟩))))
  · intro q
    have adj := q.1
    have sib := q.2
    change (view j.A.M.L j.A.F j.A.M.B (atTime j.A.h i) x).adjacent side at adj
    have eq := (location j.A.M.L j.A.F adj).2.2
    change siblings (j.A.F (j.A.h x i)).toCell
      ((view j.A.M.L j.A.F j.A.M.B (atTime j.A.h i) x).side side).toCell side at sib
    rw [eq] at sib
    exact gap i ⟨zi,h⟩ sib
  intro cov
  rcases cov with c|c|c|c
  · exact ends i ⟨au.trans l,h⟩ c.2
  · have q := c.1
    change (j.A.F (j.A.h x i)).kind.extension side at q
    rw [m] at q
    simp [Kind.extension] at q
  · obtain ⟨⟨k,q⟩,_⟩ := c
    exact Kind.noConfusion (m.symm.trans q)
  exact Kind.noConfusion (m.symm.trans c.1)
end
end Gacs.Paper.Frontier.Stage
#print axioms Gacs.Paper.Frontier.Stage.marked_falls
