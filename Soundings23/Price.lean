module

public import Soundings23.Row
public import Soundings23.Time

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
namespace Slot
variable (p : Slot a init)

theorem prices (base : p.p.a=p.p.u) (wide : Harbor.nearGuard j p.p.y p.p.a)
    (after : a.z+2000*halfRead j.s ≤ p.s.summit) :
    e.a+3*j.s.high ≤ p.p.u ∧ e.v ≤ p.p.u+j.s.next.high ∧
    a.T ≤ p.s.summit+1000000000000000000000000000*halfRead j.s := by
  have dry : j.clearBand p.p.y (a.z+18*j.s.high) a.T := by rw [p.home];exact a.dry
  have mem : belonging j.A p.p.y a.y a.T := by rw [p.home];exact a.mem
  have prev : ∀ c, a.z+21*j.s.high ≤ c → c ≤ a.T → c+3*j.s.high ≤ e.v →
      ¬captures j.r j.h p.p.y c := by rw [p.home];exact a.last
  have owners : ∀ X b, LastOwner (g:=g) j p.p.y X b a.T → b < a.z+2000018*j.s.high := by
    rw [p.home];exact a.owners
  have loc : j.reach p.p.y a.x := by rw [p.home];exact a.reachAt
  obtain ⟨fund,budget⟩ := Thrust.firstPrice init e p.p p.s base wide
    (p.home.trans a.side) loc a.hit p.first after a.start a.signal prev owners
  exact ⟨fund,le_self_add.trans budget.le,Thrust.summitPrice init p.p p.s p.first after dry mem
    (fun c h k => prev c h (le_self_add.trans k) (k.trans a.signal.1.le)) owners⟩

theorem chargeAt (init : j.startBirth) (clock : Twenty.Clock j.r j.h j.c j.M)
    (left : a.T ≤ U+1000000000000000000000000000*halfRead j.s)
    (right : U ≤ a.T) : Charge j e a.o U a.x a.z := by
  have fee := passage_room j.s (Assembly.receiver.room g)
  have wide := Tide.large_half j
  have pos := Tide.high_pos j
  have active : Ten.active j.s.next.high e.a a.z := by
    have lo := a.start
    have hi := a.stop
    have stop : e.v ≤ e.a+2*j.s.next.high := e.soon
    constructor
    · rify at lo fee wide pos ⊢;linarith only [lo,fee,wide,pos]
    rify at hi stop fee wide pos ⊢;linarith only [hi,stop,fee,wide,pos]
  have inside : 10*e.x-21*(j.s.next.B:ℤ) ≤ 10*a.x ∧ 10*a.x < 10*e.x+31*(j.s.next.B:ℤ) := by
    have near := a.near
    have reachAt := a.reachAt
    unfold Stage.reach at reachAt
    rw [abs_le] at near
    omega
  refine ⟨active,inside,a.reachAt,a.hit,init,clock,
    right.trans_lt a.signal.1,?_,.inr ?_,a.stop.trans le_self_add⟩
  · have soon := a.signal.2.1
    rify at fee wide pos soon left ⊢;linarith only [fee,wide,pos,soon,left]
  have cost := a.cost
  rify at wide pos cost ⊢;linarith only [wide,pos,cost]

end Slot

end
end Gacs.Paper.Frontier.Cradle.Glass.Soundings
