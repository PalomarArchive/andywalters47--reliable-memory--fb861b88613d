module

public import Estuary23.ExactTag23
public import Estuary23.OldAnchor23
public import Gacs.Paper.Frontier.WorkBandExecution
public import Gacs.Paper.Frontier.WorkBandBoundary

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Harbor
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Gap15 Stage.Pending WorkBand WorkBand.Cycle
open scoped Classical
noncomputable section
set_option maxRecDepth 4500
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {e : j.New} {o x y : ℤ} {T z : Time} {d : Bool}
local notation "A" => Ribbon.receiver305 g

theorem update (k : j.Task) (init : j.startBirth) (done : installed j init)
    (fund : 3*j.s.high ≤ k.u) (strip : ∃ D, Range j k.x k.u T D) :
    ∃ D, (Range j k.x k.u T D ∨
        (k.u + j.s.next.low ≤ D ∧ Stretch j k.x (seedAt j.s k.u) D (j.s.Q/2))) ∧
      (decoded j.r j.h k.x k.v).2 = j.U.Tr (atMachine A j k.x (seedAt j.s k.u) D) := by
  apply k.workCases
  · intro dry
    obtain ⟨D,b,_,paid,_,out,wire,home,clear⟩ := realDecision g k init dry
    have stamp := Loading.Post.firstCut A j k (Assembly.receiver.room g) init
    have low := b.strip.elapsed b.room (seed_date fund) paid stamp.2.1.now.2 b.late
    refine ⟨D,.inr ⟨low,b⟩,?_⟩
    have safe : protectedReads j.r j.h := fun _ _ =>
      Nineteen.transparent j.r j.h j.gridline j.ground.regular
        (j.guarded_handover (Assembly.receiver.room g) init)
    have cfg := Assembly.receiver.uniformAt g j.n
    obtain ⟨boot,steps,calls,effect,finish⟩ := wire.2.1
    let r := watch Assembly.receiver g k out
    let w := r.report (Assembly.receiver.blind g j.n) cfg.1 home clear boot steps calls effect finish
    have eq := Twenty.executed _ _ cfg.1 cfg.2 clear w.run
    have dep := (departing j k safe finish).1
    exact (congrArg Prod.snd dep).trans (eq.trans (congrArg j.U.Tr wire.1))
  intro wet
  obtain ⟨D,b⟩ := strip
  exact ⟨D,.inl b,exactAt init b fund (done k wet)⟩

/-- Precisely the physical computation still required from the staged
dual-approval rule. The output's random coordinate is irrelevant. -/
def bidResult (j : MachineStage g) (e : j.New) (d : Bool) (o y : ℤ) (T : Time) :=
  ∀ c, 3*j.s.high ≤ c → captures j.r j.h o c →
    j.clearBand o (leadIn j.s c) T → c ≤ T → T ≤ c+j.s.next.high →
    belonging j.A o y T → j.s.process+4*j.s.Q < (j.data y T).core.val.age.val →
    (j.data y T).core.val.growing (!d) = true →
    (j.data y T).core.val.color = e.read.2.1.core.val.color →
    ∀ D, (Range j o c T D ∨
        (c + j.s.next.low ≤ D ∧ Stretch j o (seedAt j.s c) D (j.s.Q/2))) →
      ∀ w : j.U.S, w.2 = j.U.Tr (atMachine A j o (seedAt j.s c) D) → signaled j e d w

theorem payment (p : Charge j e o T x z) (done : installed j p.actual)
    (side : o = Ten.shift e.x d j.s.next.B)
    (visible : signaled j e d (decoded j.r j.h o T)) (dry : j.clearBand o e.a T)
    (mem : belonging j.A o y T)
    (late : j.s.process+4*j.s.Q < (j.data y T).core.val.age.val)
    (flag : (j.data y T).core.val.growing (!d) = true)
    (ink : (j.data y T).core.val.color = e.read.2.1.core.val.color)
    (pay : bidResult j e d o y T) :
    (∃ w, Newborn.ArmAt j e (d,w)) ∧ standing j.r j.h o e.v := by
  apply p.result side visible
  intro k site date _ _ _ old
  have close : |o-e.x| ≤ (j.s.next.B:ℤ) := by
    rw [side,abs_le]
    unfold Ten.shift
    split <;> omega
  obtain ⟨fund,earlier,strip⟩ := p.ranged k site close date visible.1 old dry mem late
  obtain ⟨D,period,eq⟩ := update k p.actual done fund strip
  have cap := Loading.Post.firstCut A j k (Assembly.receiver.room g) p.actual
  have fee := p.timely visible.1 date (fun t a b => old t ⟨a,b⟩)
  rw [site] at earlier period eq cap
  have paid := pay k.u fund cap earlier date fee mem late flag ink D period _ eq
  exact ⟨paid.1,fun _ => paid⟩
end
end Gacs.Paper.Frontier.Cradle.Glass.Harbor
