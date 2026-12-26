module

public import Gacs.Paper.S17.GatePressure
public import Gacs.Paper.S17.FinalWatch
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

/-! §17.2. Actual support behind each tip at the moment of contact. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.Chain
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
open Fifteen Gap15 Control.Gate
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {k n l : ℕ} {a b t u : Time}

abbrev eye (j : Stage p d) (x : ℤ) (k : ℕ) (r : Bool) (n : ℕ) (u : Time) :=
  j.readControl (pointAt j x k r n) u

namespace Duel
variable (q : Duel j x k a b)
include q


/-- Equality of the whole rear-facing port, including the tested depth. -/
theorem facing_rear (r : Bool) (le : n ≤ 42) (h : t ∈ Set.Icc a b) :
    (eye j x k r n t).side (!r) = (eye j x k r (n+1) t).center := by
  have pos := (q.arm r (by omega : n < 44) h).1
  have live := q.life _ (Nat.lt_of_succ_lt (q.inside r (by omega : n ≤ 44)).2)
  have run := q.life _ (Nat.lt_of_succ_lt (q.inside r (by omega : n+1 ≤ 44)).2)
  have peer : member j.A (Gap15.near j.A (pointAt j x k r n) (!r)) t :=
    pos.symm ▸ run.live t h
  have l : member j.A (pointAt j x k r n) t := live.live t h
  have e := (j.contact_at l peer (live.tests _ h)).2
  rw [pos] at e
  exact e

/-- Each additional pair of high dwells raises the proven lower
bound on the real depth field by one along the paired arm. -/
theorem charged_depth (r : Bool) (space : n+l ≤ 42)
    (late : a+2*j.s.high+(l:Time)*(2*j.s.high) ≤ t) (stop : t ≤ b) :
    l < (((eye j x k r n t).center.2.depth (!r)).val) := by
  induction l generalizing n t with
  | zero => exact ((eye j x k r n t).center.2.depth (!r)).property.1
  | succ l ih =>
    let m := a+2*j.s.high+(l:Time)*(2*j.s.high)
    have paid : m + 2*j.s.high ≤ t := by
      simpa only [m,Nat.cast_succ,add_mul,one_mul,← add_assoc] using late
    have am : a ≤ m := le_self_add.trans le_self_add
    have on := Nat.lt_of_succ_lt (q.inside r (by omega : n ≤ 44)).2
    have run := (q.life _ on).during am (le_self_add.trans paid) stop
    obtain ⟨u,au,ut,_,out⟩ := run.latest paid
    have time : u ∈ Set.Icc a b := ⟨am.trans au,ut.le.trans stop⟩
    have w := j.physical (atTime j.h u) (pointAt j x k r n) _ out
    have live : (j.cell (j.A.h (Seventeen.baseAt j.A x (tooth k r n)) t)).2.kind = .member :=
      run.live t ⟨le_self_add.trans paid,le_rfl⟩
    change l+1 < ((j.cell (j.A.h (Seventeen.baseAt j.A x (tooth k r n)) t)).2.repair.depth (!r)).val
    refine lt_of_lt_of_le ?_ (w.atLeast (by rw [live]; decide) (!r))
    have rear := q.facing_rear r (by omega : n ≤ 42) time
    have paid' := ih (n:=n+1) (by omega) au time.2
    have calm : ((Control.read (eye j x k r n u)).side (!r)).dying.self = false := by
      change ((eye j x k r n u).side (!r)).2.death.dying = false
      rw [rear]
      exact q.arm_awake r (by omega) (le_self_add.trans au) time.2
    have cmp : lendsDepth (Control.read (eye j x k r n u)) (!r) :=
      ⟨⟨(q.rear r (by omega) time).1,not_end (q.paired_back r (by omega) time)⟩,calm⟩
    change l+1 < (Thirteen.watch (lendsDepth (Control.read (eye j x k r n u)) (!r))
      (((eye j x k r n u).side (!r)).2.depth (!r))).val
    rw [rear,Thirteen.watch,ite_eq_left cmp]
    simp only [Thirteen.count,healSpan,delta]
    omega

end Duel
end
end Gacs.Paper.Frontier.Stage.Chain

