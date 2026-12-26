module

public import Soundings23.Initial
public import Soundings23.Second
public import Soundings23.Link
public import Soundings23.Price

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

/-- Evaluate the earlier instruction at the paid end of its protected strip.
If a switch intervenes, handle its own trajectory independently. -/
theorem source (clock : Twenty.Clock j.r j.h j.c j.M)
    (finish : installed j init) (old : Prior a) (good : ¬Exception j init e) :
    Newborn.originAt j e := by
  obtain ⟨p,base,wide,byT,last⟩ := initial init old
  obtain ⟨after,word,_⟩ := p.answer old good
  obtain ⟨funded,upper,floor⟩ := p.prices base wide after
  let U := min a.T p.s.summit
  have right : U ≤ a.T := min_le_left _ _
  have height : U ≤ p.s.summit := min_le_right _ _
  have first : p.p.u ≤ U := le_min byT p.s.above.date.1
  have afterHit : a.z ≤ U := le_min (le_self_add.trans a.offset) (le_self_add.trans after)
  have left : a.T ≤ U+1000000000000000000000000000*halfRead j.s := by
    unfold U
    rcases le_total a.T p.s.summit with h|h
    · rw [min_eq_left h]
      exact le_self_add
    rw [min_eq_right h]
    exact floor
  have charge := Slot.chargeAt (a:=a) init clock left right
  have strip : linkedDates j.r j.h a.o p.p.u U := by
    rw [←p.home]
    exact link p.p p.s p.cap base height p.span
  have stamp : captures j.r j.h a.o p.p.u := by rw [←p.home];exact p.cap
  have bid : signaled j e (!a.d) (decoded j.r j.h a.o U) := by
    apply paidDisplay init a.side stamp first ((le_self_add.trans funded).trans first)
      charge.recent.le (charge.recent.le.trans upper) strip
    intro t period found
    have eq := le_antisymm (last t (period.2.trans right) found) period.1
    rw [eq]
    exact word
  obtain ⟨⟨w,ok⟩,live⟩ := charge.result a.side bid
    (on_switch old good finish right afterHit charge bid.1)
  rw [a.side] at live
  exact .inl ⟨(!a.d,w),ok,live⟩

theorem resolve (clock : Twenty.Clock j.r j.h j.c j.M)
    (finish : installed j init) (strike : OldStrike j e) :
    Newborn.originAt j e ∨ Exception j init e := by
  by_cases bad : Exception j init e
  · exact .inr bad
  obtain ⟨a⟩ := recoverRow strike
  have old : Prior a := Classical.byContradiction fun h => bad ⟨a,.inl h⟩
  exact .inl (source clock finish old bad)

end
end Gacs.Paper.Frontier.Cradle.Glass.Soundings
