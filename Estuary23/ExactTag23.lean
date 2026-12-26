module

public import Estuary23.Chosen
public import Estuary23.Pins
public import Estuary23.Home

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Harbor
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template Live.Parity Live.Parity.Height Live.Recover
open Stage Gap15 Stage.Pending WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Loading
open Caller.Field
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 4500
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {o : ℤ} {T c D : Time} {k : j.Task}

variable {r : Fin 3}
local notation "A" => Ribbon.receiver305 g
local notation "start" => seedAt j.s k.u

private theorem inputEq {S : Type} {l r : Ten.Input S} (c : l.center = r.center)
    (s : ∀ d, l.side d = r.side d) (p : ∀ d, l.adjacent d = r.adjacent d) : l = r := by
  cases l
  cases r
  have := funext s
  have := funext p
  congr

theorem selected (init : j.startBirth) (other : Bool)
    (b : Range j k.x k.u T D) (fund : 3*j.s.high ≤ k.u) :
    let w := Shelter.select k GTargets.relight_bound init (Shelter.picked k GTargets.relight_bound init other)
    Shelter.arg g k w = atMachine A j k.x start D := by
  intro w
  let a := Ribbon.receiver305 g
  let p := Shelter.read k GTargets.relight_bound init other
  have range : k.u ∈ Set.Icc start D := ⟨le_self_add.trans (seed_date fund).le,b.order⟩
  change Upper.dress (rowHue j k.x k.u) (Shelter.bareArg g k w) =
    Upper.dress (rowHue j k.x start) (bareMachine A j k.x start D)
  refine (congrArg (fun c => Upper.dress c (Shelter.bareArg g k w)) (partialHue a j (b.heard fund) range)).trans ?_
  apply congrArg (Upper.dress _)
  apply inputEq
  · have cap := Loading.Post.firstCut a j k (Assembly.receiver.room g) init
    exact (partialHome a j (b.heard fund) (b.dates fund) range cap).symm
  · intro d
    exact (p.snapSide d).trans (exactSide p b fund (beforeStrike k init b other) d)
  exact exactPins init other b fund

/-- The actual update uses the entirely pre-strike computation. Its random
bit is outside this equality. Only the existing Finish premise is used. -/
theorem exactAt (init : j.startBirth) (b : Range j k.x k.u T D)
    (fund : 3*j.s.high ≤ k.u)
    (done : Twenty.finish j.r j.h k.x k.a k.v (Shelter.projected g k
      (Shelter.select k GTargets.relight_bound init (Shelter.canonical k GTargets.relight_bound init)))) :
    (decoded j.r j.h k.x k.v).2 = j.U.Tr (atMachine A j k.x start D) := by
  have safe : protectedReads j.r j.h := fun _ _ =>
    Nineteen.transparent j.r j.h j.gridline j.ground.regular
      (j.guarded_handover (Assembly.receiver.room g) init)
  have m := (Twenty.first j.r j.h k.event).1.trans k.event.2.2.1.1.le
  have pos : 0 < Nineteen.lookback j.s := by
    have := (stages j.s).1
    have := (scales_pos j.s.plan.large j.s.n).2.2
    unfold Nineteen.lookback
    positivity
  have fee := read_prior j.r j.h safe k.openAt m k.event.2.2.2 k.v le_rfl
    (lt_add_of_pos_right _ (by positivity))
  have written := finish_reads j.r j.h k.x k.a k.v j.gridline k.openAt safe k.event fee done
  exact (congrArg Prod.snd written).trans (congrArg j.U.Tr
    (selected init (decide (skip k GTargets.relight_bound init = 1)) b fund))

end
end Gacs.Paper.Frontier.Cradle.Glass.Harbor
