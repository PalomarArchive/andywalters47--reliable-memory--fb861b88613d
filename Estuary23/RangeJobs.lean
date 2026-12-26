module

public import Estuary23.SliceEarly23
public import Gacs.Paper.Frontier.WorkBandAllJobs
public import Gacs.Paper.Frontier.ShelterObserved
public import Gacs.Paper.Frontier.WorkBandSealed
public import Gacs.Paper.Frontier.WorkBandMoments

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
namespace Range
variable (b : Range j o c T D) (fund : 3*j.s.high ≤ c)
include b fund

theorem heard : Hearing j o (seedAt j.s c) D (j.s.Q/2) := by
  have lo : seedAt j.s c+j.s.high ≤ c :=
    (add_le_add le_rfl (by rw [two_mul];exact le_self_add)).trans (seed_date fund).le
  refine ⟨b.run,le_trans (by decide) (Assembly.receiver.room g),b.low.opening,lo.trans b.order,?_⟩
  intro i on
  exact Nat.succ_le_of_lt (lt_of_le_of_lt ((Nat.le_add_right ..).trans (Nat.le_add_right ..)) (b.old i on))

theorem deck : Serving.Deck j o (seedAt j.s c) D (j.s.Q/2) j.s.compute := by
  let h := b.heard fund
  refine ⟨b.run,h.room,h.time,?_,fun {_ _} => h.heated⟩
  intro i on
  have x := h.small on
  have y := WorkBand.compute j.s h.room
  have := (stages j.s).1
  omega

theorem dates :
    Serving.Dates j o (seedAt j.s c) D (moment (Ribbon.receiver305 g) j o (seedAt j.s c) D) := by
  let a := Ribbon.receiver305 g
  have m := b.heard fund
  constructor
  intro i on d left right
  have low : heightAt j o i (seedAt j.s c) < d-1 := by
    have := m.small on
    have := WorkBand.compute j.s m.room
    omega
  have high := b.old i on
  unfold heightAt WorkBand.point at high
  have days : seedAt j.s c ≤ D := le_self_add.trans m.time
  have cut : Caller.directed a j i (d-1) (fun _ => ()) (fun _ => ()) :=
    fun _ _ _ _ _ => by simp
  obtain ⟨q,v,edge,_⟩ := Caller.pick a j b.run m.time le_rfl le_rfl days on cut low (lt_of_le_of_lt ((Nat.sub_le d 1).trans (right.trans le_self_add)) high)
  have z : d-1+1 = d := by omega
  have f : ∃ t, Arrived a j o (seedAt j.s c) D i d t :=
    ⟨v,⟨(edge.below.trans edge.call.before).le,edge.bound⟩,edge.new.trans z,
      q,edge.below,edge.call,congrArg Nat.succ edge.old |>.trans z⟩
  have ok : Arrived a j o (seedAt j.s c) D i d (moment a j o (seedAt j.s c) D i d) := by
    unfold Caller.Field.moment;rw [dite_eq_left f];exact f.choose_spec
  exact ⟨ok.date,ok.atAge,ok.rose⟩

end Range
end
end Gacs.Paper.Frontier.Cradle.Glass.Harbor
