module

public import Race.Counted
public import Latch24
public import Lantern23.Result
public import Gacs.Paper.Frontier.TraverseBound
public import Gacs.Paper.Frontier.TraverseEntry
public import Gacs.Paper.Frontier.BirthTape
public import Gacs.Paper.Frontier.GuardPrintSignal
public import Channel.Descend
public import Gacs.Paper.Frontier.HueIssue
public import Gacs.Paper.Frontier.IgnitionUse

/-! What §§16-20 prove about the installed machine without any open input.
These proofs are those of Healing, StruckReceipt and Play, copied with the
frontier parameter replaced by `Base`, which has no fields: they never used
the growth field or the color field. -/

@[expose] public section

namespace Gacs.Paper

structure Base : Prop where

theorem Base.relight (_f : Base) : Frontier.GTargets.actual := Frontier.GTargets.relight_bound

open MeasureTheory Eleven SelfOrg Twelve Thirteen Fifteen Nineteen Twenty Frontier in
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem Base.finishIsland (_f : Base) : ∀ g (j : Stage (Assembly.receiver.design g) g.val) (e : j.Task)
    (_wet : e.Struck) (init : j.startBirth),
    let w := WorkBand.Cycle.Shelter.select e GTargets.relight_bound init (WorkBand.Cycle.Shelter.canonical e GTargets.relight_bound init)
    Twenty.finish j.r j.h e.x e.a e.v (WorkBand.Cycle.Shelter.projected g e w) :=
  WorkBand.Cycle.Deposit.finish_island

namespace Base
open Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section
section A
variable (f : Base) (g : Goal)
open Fifteen

variable (j : Stage (Assembly.receiver.design g) g.val)

include f

/-- §§16–17. Compare the real sampled clock with both
time bounds. The ongoing case traces the displayed word back to
its capture. Only the remaining physical cases ask for a §15.16 trace. -/
theorem clocks (init : j.startBirth) : Clock j.r j.h j.c j.M := by
  have work : j.restoredOnDemand := GTargets.fromService (GTargets.serviceOfCensus f.relight.clock) g j init
  constructor
  · intro x a u v w k _
    let e : j.Closed := Stage.Closed.fromPair j x a u v w k
    have room : 400000000 ≤ j.s.plan.R :=
      le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)
    exact e.from_service room (hand g j init) work
  · intro x y a u v w k l
    let e : j.Pending := ⟨x,y,a,u,v,w,k,l⟩
    have narrow := WorkBand.filtered e (Stage.paid (Assembly.receiver.room g) j) (Assembly.receiver.room g)
    by_cases w : WorkBand.waiting e
    · exact Cradle.Glass.Thrust.wait_closed init e (WorkBand.earned g j e w)
    have done : ¬e.traceWork := fun h => w (narrow h)
    exact e.restoredBound (Stage.paid (Assembly.receiver.room g) j) (Assembly.receiver.room g) init work
      (fun h => (done h).elim) (fun h => (done h).elim)
      (fun h => (done h).elim) (fun h => (done h).elim)

end A
section B
variable (f : Base) (g : Goal)
include f
variable (j : Stage (Assembly.receiver.design g) g.val)
open WorkBand.Cycle

/-- The interpreter at the logical input certifies the actual Finish.
CommonRead and the fast tap use one and the same observation. -/
theorem struckRun (init : j.startBirth) (seen : MailTime.seen g j) (e : j.Task) (wet : e.Struck) :
    (∃ work : Work (Assembly.receiver.design g).program (Assembly.receiver.frame g j.n)
          j.r j.h e.x e.a e.u e.v, Twenty.guarded j.r j.h e.x e.a true →
        ∀ cfg law, Twenty.commonRead j.r j.h e.x e.a e.v e.u
          (evaluation (Assembly.receiver.design g).program (Assembly.receiver.frame g j.n)
            j.r j.h cfg law e.before work)) ∧
    (Twenty.guarded j.r j.h e.x e.a true → MailTime.fast g j e) :=
  let q := Shelter.canonical e f.relight init
  let w := Shelter.select e f.relight init q
  GuardPrint.physical g j e w init (f.clocks g j init)
    (f.finishIsland g j e wet init) (fun wide => Shelter.ports_closed g j e wet init seen wide (Gated.exposure e wide).2.2)

/-- Use this level’s early reads to supply the repair reads needed for the next level. -/
theorem readDuringRepair (init : j.startBirth) (seen : MailTime.seen g j) :
    MailTime.repairReads g j := by
  intro ok x lo hi life e _ _ _ hit gate
  exact (f.struckRun g j init seen e (e.recover hit)).2 gate

end B
section C
variable (f : Base) (g : Goal)
include f
variable (j : Stage (Assembly.receiver.design g) g.val)

open WorkBand.Cycle

/-- The actual clear cycle supplies its own input and result. Both an
intact trial in a damaged period and the direct clean latch observation
must give one simultaneous reading inside the same time bounds. -/
theorem bothCases (init : j.startBirth) (seen : MailTime.seen g j) (e : j.Task) :
    ∃ w : Work (Assembly.receiver.design g).program (Assembly.receiver.frame g j.n)
          j.r j.h e.x e.a e.u e.v, Twenty.guarded j.r j.h e.x e.a true →
        ∀ cfg law, Twenty.commonRead j.r j.h e.x e.a e.v e.u
          (evaluation (Assembly.receiver.design g).program (Assembly.receiver.frame g j.n)
            j.r j.h cfg law e.before w) := by
  apply e.workCases
  · intro clear
    obtain ⟨out,run⟩ := (MailTime.visibleRun g j init (Shelter.common_latch g j init seen) e clear).1
    exact ⟨WorkBand.Cycle.Run.work Assembly.receiver g e out run,
      WorkBand.Cycle.Run.observed Assembly.receiver g e out run⟩
  · intro wet
    exact (f.struckRun g j init seen e wet).1

set_option maxRecDepth 40000 in
/-- The simulation work and the arrival tests reuse the very same observation.
No independent upper switch or successful delivery is an assumption. -/
theorem localPeriod (init : j.startBirth) (seen : MailTime.seen g j) :
    Played (Assembly.receiver.design g).program (Assembly.receiver.frame g j.n) j.r j.h j.c j.M where
  exchange := hand g j init
  clock := f.clocks g j init
  work x a u v guard pair past := by
    let e : j.Task := ⟨x,a,u,v,guard,pair,past⟩
    exact f.bothCases g j init seen e
  birth x a v guard new hit := by
    let e : j.Born := ⟨x,a,v,guard,new,hit⟩
    let read := Newborn.readback j e
    let o := read.src
    exact ⟨⟨o.input,read.vacant,read.clearInput,o.control,o.pkts,
      Newborn.echo j e (Uniform.Live.Recover.Receiver.literal 305 128) rfl (Cradle.Glass.residual.2 (Cradle.Glass.restore_late (Cradle.Glass.restore_restricted (Cradle.Glass.restore_renewal (Cradle.Glass.restore_cover (Cradle.Glass.restore_return (Cradle.Glass.restore_spent (Cradle.Glass.restore_band (Cradle.Glass.restore_loss (Cradle.Glass.restore_exit (Cradle.Glass.restore_barrier (Cradle.Glass.restore_reset (Cradle.Glass.restore_post (Cradle.Glass.restore_recent (Cradle.Glass.restore_cone (Cradle.Glass.restore_blank (Cradle.Glass.restore_native (Cradle.Glass.restore_shoulder (Cradle.Glass.restore_phase (Cradle.Glass.restore_twin (Cradle.Glass.restore_wake (Cradle.Glass.restore_pace (Cradle.Glass.restore_break (Cradle.Glass.restore_spring (Cradle.Glass.restore_debit (Cradle.Glass.restore_recall (Cradle.Glass.restore_dawn (Cradle.Glass.restore_span (Cradle.Glass.restore_onset (Cradle.Glass.restore_delay (Cradle.Glass.restore_reach (Cradle.Glass.restore_cross (Cradle.Glass.restore_passage (Cradle.Glass.restore_blackout (Cradle.Glass.restore_provenance (Cradle.Glass.restore_mass Cradle.Glass.centre_result))))))))))))))))))))))))))))))))))) g j init seen e),read.control.symm,emptyBirth (Ribbon.receiver305 g) j e o⟩,fun _ => Newborn.recorded j e (Cradle.Glass.origin_lantern
        (fun g j i => f.clocks g j i)
        (fun g j i k hit => f.finishIsland g j k hit i) g j init seen e)⟩
  attempted x a _ late tests empty side bids := by
    exact .inl (SteadyBirth.contested_birth (SteadyBirth.machine j) init late tests
      (fun y p q v v₀ v₁ z => empty y p q ⟨v,v₀,v₁,z⟩) bids)

/-- An induction on this path supplies the actual entry and the early
physical taps. A later level is never assumed reliable. -/
theorem entryAndSeen : j.startBirth ∧ MailTime.seen g j := by
  have all := Stage.climbWith (owner:=Assembly.receiver) (g:=g)
    (MailTime.seen g) (MailTime.floorSeen g)
    (fun z init seen => f.localPeriod g z init seen)
    (Ignition.activate (Ignition.printed (Cradle.Glass.residual.1 WorkBand.Cycle.Shelter.Duet.FirstInk.Impact.initialTape)).1 g)
    (fun z init seen _ ok => MailTime.nextWindow g z init (Shelter.common_latch g z init seen)
      (f.readDuringRepair g z init seen) ok) j.trial j.w j.start j.n
  obtain ⟨_,birth,reads⟩ := all
  exact ⟨birth,reads⟩

theorem firstBirth : j.startBirth := (f.entryAndSeen g j).1

/-- Preserve the original global recovery pin. This corollary comes
after the path induction. It is never used to build that induction. -/
theorem recoveryPin : GTargets.recovery :=
  fun goal stage => GTargets.stageRecovery (GTargets.serviceOfCensus f.relight.clock) goal stage (f.firstBirth goal stage)

theorem played : Stage.evaluated Assembly.receiver g j :=
  f.localPeriod g j (f.firstBirth g j) (f.entryAndSeen g j).2

variable (m : Trial (Assembly.receiver.design g).base g.val)

theorem localTransport : LocalTransport (Assembly.receiver.design g).orbit m :=
  transport m
    (fun j _ c => c.keeps (c.pending (f.firstBirth g j))
      (c.paid_birth (f.firstBirth g j)) c.source_guard)
    (fun j _ c t =>
      let r := f.firstBirth g j
      c.first_of_launch (c.after_two r) (c.after_early r) (c.keeps (c.pending r) (c.paid_birth r) c.source_guard)
        t (c.launches (c.pending r) (c.paid_birth r) c.source_guard (c.after_early r) t))
    (fun j _ c t =>
      let r := f.firstBirth g j
      c.second_of_launch (c.after_two r) (c.after_early r) (c.keeps (c.pending r) (c.paid_birth r) c.source_guard)
        t (c.launches (c.pending r) (c.paid_birth r) c.source_guard (c.after_early r) t)
        (c.repeats (c.pending r) (c.paid_birth r) c.source_guard t))
    (fun _ w => w.ancestry)

/-- §§20.6 and 21.8. Once local replenishment is available, no
additional gap-coverage assumption is needed for the bracket. -/
theorem entry : GTargets.entry := by
  intro goal stage
  have large := Assembly.receiver.large goal
  exact Traverse.entry stage large
    (f.localTransport goal stage.trial stage.n stage.w stage.start stage.ok).1
    (Traverse.front stage (Traverse.old stage large))

/-- §21.8. The arms enter, both levels hold their ground, and a captured row has the color of its letter. -/
theorem defense : GTargets.defense := by
  intro goal stage up s keep x a warm dry top
  obtain ⟨fill,go⟩ := f.localTransport goal stage.trial stage.n stage.w stage.start stage.ok
  obtain ⟨fill',_⟩ := f.localTransport goal stage.trial (stage.n+1) stage.w stage.start up
  refine SteadyBirth.descend goal up fill' fill go keep (fun y down high => ?_) (fun z t u on cap word d seen i iQ => ?_) warm dry top
  · exact reached _ _ _ _ _ stage.ok.1 fill down
      (Twenty.Attribution.fill _ _ _ _ _ high (f.entry goal stage up y a down high))
  · have hue := WorkBand.captured_hue (Ribbon.receiver305 goal) stage on cap word iQ
    have shape := ((SteadyBirth.above stage up).display.mp seen).2
    exact hue.trans (congrArg (fun v => v.color 0) shape)

/-- The samples are anchored on the same paths and the visible colors
are those extracted by the selected tape layout. -/
theorem physical : Physical (Assembly.receiver.design g).qread (Assembly.receiver.hardware g) m where
  play n w e h := f.played g ⟨m,n,w,e,h⟩
  samples n x a := by
    let k := Time19.patient g m n x a
    exact ⟨⟨k.sites,k.when,Time19.patientDated g m n x a,Time19.patientCausal g m n x a⟩,
      GuardPrint.signal f.relight f.finishIsland f.clocks f.firstBirth g m n x a⟩
  present n w e h := f.defense g ⟨m,n,w,e,h⟩


end C
end
end Base
end Gacs.Paper
#print axioms Gacs.Paper.Base.physical
#print axioms Gacs.Paper.Base.localTransport
#print axioms Gacs.Paper.Base.firstBirth
