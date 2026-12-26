module

public import Soundings23.Pin
public import Soundings23.SelfRead23
public import Harbor23.WingPay23
public import Gacs.Paper.Frontier.ShelterObserved

@[expose] public section

/- The actual input to each of the two paid launches in the presence of a strike.
Distinguish the observed old request from approval by the next header. -/
namespace Gacs.Paper.Frontier.Cradle.Glass.Harbor
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Gap15 Seventeen.Locus Stage.SingleFlag Stage.Pending Stage.WindowCost
open Gacs.Paper.Uniform Live Live.Parity Live.Access Template
open WorkBand WorkBand.Cycle Wings WorkBand.Cycle.Shelter
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4600
set_option maxHeartbeats 2200000
variable {g : Goal} {j : MachineStage g} {q : j.RecoveryWindow} {d : Bool}
variable {s : Six.Schedule q} {r k : Fin 3} {B : Live.Votes}

theorem bidLive {s : Level} {i : Ten.Input (Control.S s)} {z : Control.D s}
    (f : Control.Follows i z) (yes : z.approval d = true) : z.kind ≠ .vac := by
  have same := f.kind
  intro vac
  have step := same.symm.trans vac
  obtain ⟨v,rfl⟩ := f.writes
  rw [Control.update,Control.commit,ite_eq_left step] at yes
  exact Bool.false_ne_true yes

theorem executedReal (a : Ten.Input j.U.S) :
    Control.Follows (Fourteen.ports (Control.alphabet j.s.next) (Upper.select a)) (j.U.Tr a).1 := by
  let a₀ := Ribbon.receiver305 g
  change Control.Follows _ (Upper.rule (s := atLevel a₀.design.base j.n) (a₀.design.slots j.n) a₀.design.program.rules (a₀.design.args j.n) a).1
  rw [Upper.rule_head (s := atLevel a₀.design.base j.n) (a₀.design.slots j.n) a₀.design.program.rules (a₀.design.args j.n) a]
  exact Control.with_result _ _

open Duet.Any
variable (e : j.Task) (init : j.startBirth)
local notation "runner" => GTargets.relight_bound
theorem fitsChosen (b : Bool) :
    Duet.Any.fitsSix (completed e).window (itinerary e runner init) _
      (chosen e init b) := scheduled e runner init b

theorem chosen_home (b : Bool) : (chosen e init b).home =
    Nineteen.letter j.r.tracks (Nineteen.block j.s j.L j.h e.x e.u) := by
  let q := (completed e).window
  let l := itinerary e runner init
  have top := l.above.date.2
  have cap : captures j.r j.h q.y q.u :=
    Loading.Post.firstCut (Ribbon.receiver305 g) j e (Assembly.receiver.room g) init
  have h : e.a ≤ e.u := (Twenty.first j.r j.h e.event).1
  have hp : q.v ≤ q.u+2*j.s.next.high :=
    e.event.2.2.2.trans (add_le_add_left h _)
  have born : Duet.Any.Born q l := by
    intro late prior
    have strike := late
    unfold Duet.Any.NotEarly at strike
    push Not at strike
    obtain ⟨t,⟨after,y,wet⟩,limit⟩ := strike
    have issue : Duet.Any.Struck q y t := ⟨after,limit.trans (add_le_add_left
      (((l.compute 0).right.hi.le.trans top).trans hp) _),wet⟩
    exact Duet.Any.born init issue l cap late prior
  exact Duet.Any.home init cap l top hp born _ (fitsChosen e init b)

theorem chosen_eq (b : Bool) :
    (chosen e init b).vote.arg = arg g e (select e runner init (picked e runner init b)) := by
  let p := Shelter.read e runner init b
  let w := select e runner init (picked e runner init b)
  have home := chosen_home e init b
  have seen : (chosen e init b).vote.seen = (bareArg g e w).side := by
    funext d
    exact ((readInputs g e runner init b).2.1 d).symm
  have ports : (chosen e init b).vote.pin = (bareArg g e w).adjacent := by
    funext d
    obtain ⟨l,m,x⟩ := Loading.Adj.locations (s:=j.s)
    have atDate (z : ℕ) (inside : z < j.s.Q) :
        clip g e (w.tag d z) = (p.run.boot z:Time) := by
      have span := p.run.launch z inside
      have start : e.u ≤ (p.run.boot z:Time) := p.within.1.trans (le_self_add.trans span.warm.le)
      have endAt := span.ends.trans p.within.2.2
      change min e.v (max e.u (p.run.boot z:Time)) = _
      rw [max_eq_right start,min_eq_right endAt]
    change _ = pin g e w d
    unfold Shelter.pin
    dsimp only
    rw [atDate _ l,atDate _ m,atDate _ x]
    rfl
  have hue : rowHue j e.x (chosen e init b).vote.a = rowHue j e.x e.u :=
    pass_hue init p (scheduled e runner init b)
  change Upper.dress (rowHue j e.x (chosen e init b).vote.a) (chosen e init b).vote.bare =
    Upper.dress (rowHue j e.x e.u) (bareArg g e w)
  rw [hue]
  unfold Shelter.Any.Record.bare
  rw [vote_home,home,seen,ports]
  rfl


end
end Gacs.Paper.Frontier.Cradle.Glass.Harbor
