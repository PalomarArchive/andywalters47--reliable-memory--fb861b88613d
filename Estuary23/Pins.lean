module

public import Estuary23.Prior
public import Estuary23.BallotPeriod
public import Gacs.Paper.Frontier.RowVote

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
theorem exactPins (init : j.startBirth) (other : Bool)
    (b : Range j k.x k.u T D)
    (fund : 3*j.s.high ≤ k.u) (d : Bool) :
    let _p := Shelter.read k GTargets.relight_bound init other
    let w := Shelter.select k GTargets.relight_bound init (picked k GTargets.relight_bound init other)
    Shelter.pin g k w d = pinsAt A j k.x start D d := by
  intro p w
  let a := Ribbon.receiver305 g
  have last : p.b ≤ D := beforeStrike k init b other
  have low : start ≤ k.u := le_self_add.trans (seed_date fund).le
  have span : BallotSpan j k.x start D (j.s.Q/2) :=
    ⟨b.heard fund,fun {_} on => lt_of_le_of_lt le_self_add (b.old _ on)⟩
  have stored (i : ℕ) (ok : i < j.s.Q) :
      Adj.heldLate j k.x start D d i (siteTag a j k.x start D d i) := by
    intro t date after
    let v := Caller.Field.moment a j k.x start D i (j.s.compute+1)
    have inRange : j.s.compute+1 ≤ j.s.process := (stages j.s).2.2.1
    obtain ⟨here,atAge,_⟩ := (b.dates fund).cut i ok (j.s.compute+1) le_self_add inRange
    have age : j.s.compute ≤ heightAt j k.x i v := le_self_add.trans atAge.ge
    have eq : (Post.memory j k.x i t).latch = (Post.memory j k.x i v).latch := by
      rcases le_total t v with h|h
      · exact (Loading.still a j (b.heard fund) ok date.1 h here.2 (le_self_add.trans after)).symm
      exact Loading.still a j (b.heard fund) ok here.1 h date.2 age
    exact congrArg (fun z : Latch => (z.port d).adj) eq
  have early : Adj.Early j k.x start := by
    intro i on
    have small := (stages j.s).1
    have warm := WorkBand.compute j.s span.room
    have e := span.small on
    omega
  obtain ⟨l,m,r⟩ := Adj.locations (s:=j.s)
  have row := Adj.votedRow a j (span.passage 0) early (d:=d) (value:=pinsAt a j k.x start D d)
    ⟨_,_,_,stored _ l,stored _ m,stored _ r,rfl⟩
  have tag (i : ℕ) (ok : i < j.s.Q) :
      (Post.memory j k.x i (clip g k (w.tag d i))).narrow (Adj.rowRail d) = pinsAt a j k.x start D d := by
    let t : Time := p.run.boot i
    have when₀ := p.run.launch i ok
    have tq : k.u ≤ t := p.within.1.trans (le_self_add.trans when₀.warm.le)
    have qt : t ≤ k.v := when₀.ends.trans p.within.2.2
    have stop : t ≤ D := when₀.ends.trans last
    have date : clip g k (w.tag d i) = t := by
      change min k.v (max k.u t) = _
      rw [max_eq_right tq,min_eq_right qt]
    obtain ⟨extra,at₀,few⟩ : ∃ n, heightAt j k.x i t =
        resetAge j.s (Shelter.alternative (skip k GTargets.relight_bound init) other) + n ∧ n ≤ 17*j.s.Q :=
      ⟨_,when₀.post,by have := (stages j.s).1;omega⟩
    have room := WorkBand.interval j.s (Shelter.alternative (skip k GTargets.relight_bound init) other)
      p.run.passage.room
    have size := (stages j.s).1
    have base : j.s.compute + Eval.unit j.s ≤
        resetAge j.s (Shelter.alternative (skip k GTargets.relight_bound init) other) := by
      unfold resetAge Wave.origin;omega
    have over : j.s.compute + Eval.unit j.s ≤ heightAt j k.x i t := by omega
    have under : heightAt j k.x i t + 1 < j.s.process := by omega
    rw [date]
    exact row i ok t ⟨low.trans tq,stop⟩ over under
  unfold Shelter.pin
  dsimp only
  rw [tag _ l,tag _ m,tag _ r]
  cases pinsAt a j k.x start D d <;> rfl

end
end Gacs.Paper.Frontier.Cradle.Glass.Harbor
