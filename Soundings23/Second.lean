module

public import Soundings23.Answer
public import Soundings23.PaidTask23

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Soundings
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Gap15 Seventeen.Locus Stage.Pending WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter
open WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4800
set_option maxHeartbeats 2800000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {e : j.New}
  {init : j.startBirth} {a : Row j e} {c w U : Time}

open Harbor
local notation "runner" => GTargets.relight_bound

/-- If the signal must cross a real task, its canonical output is the one
tested at this task's own summit. Its start need not be the first capture. -/
theorem on_switch (old : Prior a) (good : ¬Exception j init e)
    (finish : installed j init) (right : U ≤ a.T) (left : a.z ≤ U)
    (charge : Charge j e a.o U a.x a.z)
    (live : j.U.L.present (decoded j.r j.h a.o U)) :
    onNext j e a.o (!a.d) U := by
  intro k loc early _ stop _ same
  have byT := early.trans right
  have cap := Loading.Post.firstCut (Ribbon.receiver305 g) j k (Assembly.receiver.room g) init
  have stamp : captures j.r j.h a.o k.u := by rw [←loc];exact cap
  have cost := charge.timely live early (fun t l r => same t ⟨l,r⟩)
  have mx : k.u ≤ a.z+21*j.s.high := (a.recentCap stamp byT).le
  have soon : a.z ≤ k.u+j.s.next.high+603*halfRead j.s :=
    left.trans (cost.trans le_self_add)
  have start : k.a ≤ k.u := (Twenty.first j.r j.h k.event).1
  have bound := k.event.2.2.2.trans (add_le_add_left start _)
  let b := decide (skip k runner init = 1)
  let f := Harbor.chosen k init b
  have eq := chosen_eq k init b
  have center : f.home = Nineteen.letter j.r.tracks (Nineteen.block j.s j.L j.h k.x k.u) := chosen_home k init b
  let p : Slot a init :=
    ⟨(completed k).window,itinerary k runner init,loc,cap,mx,soon,bound,_,f,
      fitsChosen k init b,center,.inr ⟨k,byT,stop,rfl,HEq.rfl,HEq.rfl⟩⟩
  have out : (decoded j.r j.h a.o k.v).2 = j.U.Tr p.f.vote.arg := by
    rw [←loc]
    exact (exactOutput k init finish).trans (congrArg j.U.Tr eq.symm)
  have bid := (p.answer old good).2.2 _ out
  exact ⟨bid.1,fun _ => bid⟩

end
end Gacs.Paper.Frontier.Cradle.Glass.Soundings
