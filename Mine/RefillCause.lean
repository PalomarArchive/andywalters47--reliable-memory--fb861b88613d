module

public import Mine.RefillMark
public import Gacs.Paper.S17.ApertureImmune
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

/-! The only way to lose a refilled member (load below healSpan, line behind it intact, age away
from the end of its period): its front neighbour was a linked member, and was itself lost earlier. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {s a t v w : Time}

/-- A neighbour seen as a member either stood for two dwells before the refill, or is a refill itself. -/
theorem peer_start (f : funded j.s) {y : ℤ} (early : s+2*j.s.high ≤ a)
    (test : FrontTests j.A y s t) (age : Seventeen.young j.A y s t)
    (av : a ≤ v) (vt : v ≤ t) (now : member j.A y v)
    (kept : ∀ w ∈ Set.Icc v t, member j.A y w) :
    ∃ z, z ≤ v ∧ (z+2*j.s.high ≤ a ∨ j.FreshRun y z) ∧ MemberRun j.A y z t := by
  have sa : s ≤ a := le_self_add.trans early
  by_cases old : ∀ w ∈ Set.Icc s v, member j.A y w
  · refine ⟨s,sa.trans av,.inl early,j.ground,(sa.trans av).trans vt,?_,
      fun w h => test.check (.inl rfl) h.1 h.2⟩
    intro w h
    rcases le_total w v with l|l
    · exact old w ⟨h.1,l⟩
    exact kept w ⟨l,h.2⟩
  push Not at old
  obtain ⟨u,z,dir,sz,born⟩ := restoration j.ground (j.protocol f).table test age vt now old
  refine ⟨z,born.ordered,.inr (fresh_run f test sz (born.ordered.trans vt) born),
    j.ground,born.ordered.trans vt,?_,fun w h => test.check (.inl rfl) (sz.le.trans h.1) h.2⟩
  intro w h
  rcases le_total w v with l|l
  · exact born.held w ⟨h.1,l⟩
  exact kept w ⟨l,h.2⟩

/-- A refilled member is lost only after the loss of a front neighbour that it was linked to. -/
theorem refill_cause {side : Bool} (f : funded j.s) (run : MemberRun j.A x a t)
    (fresh : j.FreshRun x a)
    (short : t ≤ a+((1549000:ℕ):Time)*j.s.high)
    (load : ∀ w ∈ Set.Icc a t, (j.fields.repair (j.h x w)).healing.val < healSpan)
    (old : (j.fields.repair (j.h x a)).decaying = false)
    (timer : j.fields.delay (j.h x a) = loaded markDelay)
    (awake : (j.cell (j.A.h x a)).2.death.dying = false)
    (middle : ∀ w ∈ Set.Icc a t, (j.A.F (j.A.h x w)).age.val+2*j.s.Q ≤ j.s.U)
    (back : Backing j.portal j.h x side a t)
    (rear : ((localView j.portal j.h x t).side side).kind = .member)
    (early : s+2*j.s.high ≤ a)
    (test : FrontTests j.A (near j.A x (!side)) s t)
    (age : Seventeen.young j.A (near j.A x (!side)) s t)
    (act : PhysicalRead j.A x t w) (lost : ¬member j.A x w) :
    ∃ v ∈ Set.Ico a t, member j.A (near j.A x (!side)) v ∧ j.contact x (!side) v ∧
      ∃ z ∈ Set.Ioc v t, ¬member j.A (near j.A x (!side)) z := by
  have size : 0 < j.s.Q := by have := (stages j.s).1; omega
  have sa : s ≤ a := le_self_add.trans early
  rcases front_loss f run fresh.born short load old timer awake
      (fun w h bad => by
        have same : (j.fields.repair (j.h x w)).age.val = (j.A.F (j.A.h x w)).age.val :=
          congrArg (fun c => c.age.val) (j.fields.actor (j.h x w))
        have := middle w h
        have := bad.2
        omega) back rear
      (fun w h => test.check (.inl rfl) (sa.trans h.1) h.2) act lost with
    ⟨fin,_⟩|⟨v,h,meet,inner,why⟩
  · have last : (j.A.F (j.A.h x t)).age.val = j.s.U-1 := fin.1
    have := middle t ⟨run.first,le_rfl⟩
    omega
  have m := run.live v h
  have now : member j.A (near j.A x (!side)) v := by
    have back₀ : near j.A (near j.A x (!side)) side = x := by
      simpa using opposite_pitch j x (!side)
    have ask := at_contact (j:=side) test j.ground (j.protocol f).table
      (sa.trans h.1) h.2 age
    rw [back₀] at ask
    refine (ask m inner meet).elim id fun cut => ?_
    have last : (j.A.F (j.A.h x v)).age.val = j.s.U-1 := cut.2
    have := middle v h
    omega
  have fell' : ∃ z ∈ Set.Icc v t, ¬member j.A (near j.A x (!side)) z := by
    by_contra! kept
    rcases why with ⟨z,l,no⟩|⟨z,l,_,split⟩
    · exact no (kept z l)
    obtain ⟨b,bv,start,col⟩ := peer_start f early test age h.1 h.2 now kept
    exact split (grant_lock f (run.until (h.1.trans l.1.le) l.2)
      (col.until (bv.trans l.1.le) l.2) fresh start h.1 bv l.1.le meet)
  obtain ⟨z,l,no⟩ := fell'
  have lt : v < z := lt_of_le_of_ne l.1 (by rintro rfl; exact no now)
  exact ⟨v,⟨h.1,lt.trans_le l.2⟩,now,meet,z,⟨lt,l.2⟩,no⟩

end
end Gacs.Paper.Frontier.Stage
#print axioms Gacs.Paper.Frontier.Stage.refill_cause
