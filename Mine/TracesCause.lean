module

public import Zero22.Timer
public import Mine.RefillThin
public import Mine.Collapse
public import Mine.RefillMark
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

/-! What can end any member, refilled or not. Nothing is assumed about its birth, its load, its mark or
its rear: either one side was open with at most 21 pitches behind it, or it was marked and open on a side
that was still linked less than 268 dwells before, or its mark timer had nearly run out, or it carried
the full load of 43. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {a s t u v w z : Time}

/-- The complete list of causes of a loss read at t, for a member resident since a ≤ z = t-267H. -/
theorem loss_cause (f : funded j.s) (run : MemberRun j.A x a t) (az : a ≤ z)
    (eq : z+267*j.s.high = t)
    (dry : ∀ w ∈ Set.Icc a t, ¬((j.fields.repair (j.h x w)).doomed = true ∧
      j.s.U-2*j.s.Q < (j.fields.repair (j.h x w)).age.val))
    (act : PhysicalRead j.A x t w) (lost : ¬member j.A x w) :
    (∃ side, ¬supportsAt (Control.cells (j.readControl x t)) side ∧
      ((j.readControl x t).center.2.depth (!side)).val ≤ delta) ∨
    ∃ side, (j.fields.repair (j.h x t)).decaying = true ∧
      ¬endCell side (j.markAt x t).toHead ∧ ¬j.contact x side t ∧
      ((∃ v ∈ Set.Icc z t, j.contact x side v) ∨
        (j.fields.delay (j.h x (z+j.s.high))).val < 100000 ∨
        ∃ v ∈ Set.Icc (z+j.s.high) t, (j.fields.repair (j.h x v)).healing.val = healSpan) := by
  have here : t ∈ Set.Icc a t := ⟨run.first,le_rfl⟩
  have m : (j.A.F (j.A.h x t)).kind = .member := run.live t here
  have k₀ : (j.readControl x t).center.2.kind = .member := m
  rcases departure (j.physical (atTime j.h t) x _ act.called) m lost with fin|⟨_,_,why⟩
  · refine (dry t here ⟨fin.2,?_⟩).elim
    have last : (j.fields.repair (j.h x t)).age.val = j.s.U-1 := fin.1.1
    have : 210 ≤ j.s.Q := (stages j.s).1
    have : 4*j.s.Q ≤ j.s.U := by unfold Level.U; omega
    omega
  rcases why with ⟨side,blocked,_,thin|kind|final⟩|⟨hot,side,_,apart,bare⟩
  · exact .inl ⟨side,blocked,thin⟩
  · exact (kind k₀).elim
  · exact (dry t here final).elim
  have inner : ¬endCell side (j.markAt x t).toHead := fun q => bare (.inl ⟨m,q⟩)
  have cut : ¬j.contact x side t := fun q => by
    have pair := (actual_pair (portal:=j.portal) (fun _ => rfl) j.ground (run.tests t here) q).1
    exact apart ⟨pair.1,pair.2⟩
  refine .inr ⟨side,hot,inner,cut,?_⟩
  by_contra! none
  obtain ⟨gap,timer,load⟩ := none
  have split : z+j.s.high+266*j.s.high = t := by rw [←eq]; ring
  have zu : z ≤ z+j.s.high := le_self_add
  have ut : z+j.s.high ≤ t := split ▸ le_self_add
  have au := az.trans zu
  by_cases old : (j.fields.repair (j.h x (z+j.s.high))).decaying = true
  · exact (marked_falls f run az le_rfl ut inner (fun w h => gap w h) old).ne split.symm
  refine Bool.noConfusion ((open_hold (run.during au ut le_rfl) ?_ (fun w h => ?_) timer
    (fun w h => dry w ⟨au.trans h.1,h.2⟩) ?_ (Bool.eq_false_iff.mpr old)).symm.trans hot)
  · rw [←split]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  · have top := (j.fields.repair (j.h x w)).healing.isLt
    have := load w h
    omega
  intro v r hit date
  have zv : z ≤ v := by
    have h : z+j.s.high < v+j.s.high := date.1.trans hit.short
    exact (lt_of_add_lt_add_right h).le
  have vt : v ≤ t := hit.before.le.trans date.2
  have n : (j.A.F (j.A.h x v)).kind = .member := run.live v ⟨az.trans zv,vt⟩
  have inner' : ¬endCell side (j.markAt x v).toHead := by
    unfold endCell index at inner ⊢
    rw [j.stored f run (az.trans zv) vt,←j.stored f run run.first le_rfl]
    exact inner
  exact ⟨side,(member_exposed _ _ n).mpr ⟨fun q => gap v ⟨zv,vt⟩ (read_link q),inner'⟩⟩

/-- A timer loaded at s is far from running out for 1,549,000 dwells, whatever happened before s. So a
member with a nearly spent timer at t was read open, or beside a dying higher load, at every call in between. -/
theorem open_since (run : MemberRun j.A x a t) (as : a ≤ s)
    (short : t ≤ s+((1549000:ℕ):Time)*j.s.high)
    (spent : (j.fields.delay (j.h x t)).val < 100000) :
    ∀ v r, PhysicalRead j.A x v r → s < r → r ≤ t → unsettled (readAt j.fields x v) := by
  intro v r hit sr rt
  have ar := as.trans sr.le
  have av : a ≤ v ∨ v < a := le_or_gt a v
  have live : (j.A.F (j.h x v)).kind.live := by
    rcases av with h|h
    · exact run.active ⟨h,hit.before.le.trans rt⟩
    have same : j.h x a = j.h x v := hit.held a h.le (as.trans_lt sr)
    change (j.A.F (j.h x v)).kind.live
    rw [←same]; exact run.active ⟨le_rfl,run.first⟩
  obtain ⟨_,_,real,q⟩ := j.clearClock.update _ _ hit.called
    (by rw [j.fields.actor]; exact live)
    (by rw [j.fields.actor]; exact run.active ⟨ar,rt⟩)
  rw [real ⟨atTime j.h v,x,rfl⟩] at q
  have write := congrArg (fun z => z.2.2.1) q
  change (repairControl (readAt j.fields x v) (j.fields.delay (j.h x v))).2.2 =
    j.fields.delay (j.h x r) at write
  refine low_geometric _ (j.fields.delay (j.h x v)) ?_
  rw [write]
  exact spent_cutoff run as short spent sr.le rt
end
end Gacs.Paper.Frontier.Stage
#print axioms Gacs.Paper.Frontier.Stage.loss_cause
#print axioms Gacs.Paper.Frontier.Stage.open_since
