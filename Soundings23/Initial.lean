module

public import Soundings23.Answer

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

/-- Recover the sender at its maximal capture through T. The first pair
gives two admissible passes. Only one is needed for this observation. -/
theorem initial (init : j.startBirth) (old : Prior a) :
    ∃ p : Slot a init, p.p.a=p.p.u ∧ Harbor.nearGuard j p.p.y p.p.a ∧
      p.p.u ≤ a.T ∧ ∀ t, t ≤ a.T → captures j.r j.h a.o t → t ≤ p.p.u := by
  obtain ⟨c,stamp,cost,byT,first,soon,latest⟩ := a.latest init old
  obtain ⟨p,home,atC,base,_,span,wide,⟨s⟩⟩ :=
    compactCycle (e:=e) init a.near a.reachAt a.hit a.start a.stop cost stamp first.le soon
  have paid : captures j.r j.h p.y p.u := by rw [home,atC];exact stamp
  have bound : p.v ≤ p.u+2*j.s.next.high := by rw [atC];exact span
  have guard : Harbor.nearGuard j p.y p.a := by rw [home];exact wide
  obtain ⟨skip,service⟩ := firstPair init paid bound s
  obtain ⟨r,ok⟩ := exists_ne skip
  obtain ⟨f,fit,center⟩ := service r ok
  let pick : Slot a init := ⟨p,s,home,paid,atC.le.trans first.le,
    soon.trans (add_le_add_left (add_le_add_left atC.ge _) _),bound,r,f,fit,center,
    .inl ⟨base,guard⟩⟩
  exact ⟨pick,base,guard,atC.le.trans byT,fun t h cap => (latest t h cap).trans atC.ge⟩

end
end Gacs.Paper.Frontier.Cradle.Glass.Soundings
