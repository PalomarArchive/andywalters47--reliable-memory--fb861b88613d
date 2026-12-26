module

public import Gacs.Paper.Frontier.CradleBoundary
public import Gacs.Paper.Frontier.CradleRead
public import Gacs.Paper.Lift21.Scored
public import Gacs.Paper.Time19.Funded
public import Gacs.Paper.Time19.PressureReadAfter
public import Gacs.Paper.Frontier.CorridorCover
public import Gacs.Paper.Frontier.CorridorGoal
public import Gacs.Paper.Frontier.CorridorInk
public import Gacs.Paper.Time19.PressureRipeApart
public import Gacs.Paper.Time19.PressureRipeFreshGoal
public import Gacs.Paper.Time19.PressureRipeGoal
public import Gacs.Paper.Time19.PressureRipeGuard
public import Gacs.Paper.Time19.PressureRipeSeen
public import Gacs.Paper.Time19.PressureTrioErase
public import Gacs.Paper.Time19.PressureTrioFirstReceiver
public import Gacs.Paper.Time19.PressureTrioIssued
public import Gacs.Paper.Time19.PressureTrioVacancy
public import Gacs.Paper.Time19.PressureTrioWake
public import Gacs.Paper.Time19.PressureTrioWakeGoal
public import Gacs.Paper.Time19.PressureTrioWins

@[expose] public section

-- kept: only what the growth proof uses
namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)
namespace Ripe
variable {g : Goal} {e : Round g} {o c y : ℤ} {u t a b v : Time} {i : ℕ} {d : Bool}

theorem Window.written (w : Window e o b) (time : v ∈ Set.Icc b (b+900000000001*e.j.s.high)) :
    Written e o v := by
  obtain ⟨fund,_,budget,d,run⟩ := w.run
  refine ⟨fund,w.floor.trans time.1,time.2.trans budget,d,?_⟩
  intro i site
  obtain ⟨t,cross⟩ := run i site
  have last : t ≤ v := by
    by_contra! late
    have germ := (cross.site v ⟨le_self_add.trans (w.floor.trans time.1),time.2⟩).2.2.1 late
    exact Kind.noConfusion (germ.symm.trans (((w.young v time).1.2.2 i site).2))
  exact ⟨t,cross.start,last,cross.stamp,cross.low,fun r h =>
    cross.site r ⟨h.1,h.2.trans time.2⟩⟩

theorem Window.first (w : Window e o b) :
    candidate e.j.r e.j.h o b ∧ Nineteen.anchor e.j.r e.j.h o b := by
  obtain ⟨i,site,d,p⟩ := w.last
  have ok : b ∈ Set.Icc b (b+900000000001*e.j.s.high) := ⟨le_rfl,le_self_add⟩
  have alive := (w.young b ok).1.cohort
  refine ⟨⟨⟨i,site,p.stamp⟩,dry (e:=e) w.near (le_self_add.trans w.run.2.2.1),
      alive⟩,Or.inl ?_⟩
  rintro ⟨t,before,lag,old⟩
  have lo : e.stop ≤ t := le_of_add_le_add_right (w.floor.trans lag)
  have dead := (p.site t ⟨lo,before.le.trans le_self_add⟩).2.2.1 before
  exact Kind.noConfusion (dead.symm.trans (old.2.2.2 i site).2)

theorem Window.recent (w : Window e o b) :
    ∃ v ∈ Set.Icc (b+settleSpan e.j.s) (b+900000000001*e.j.s.high),
      candidate e.j.r e.j.h o v ∧ patient e.j.r e.j.h o v := by
  let T := b+900000000001*e.j.s.high
  have price : b+settleSpan e.j.s + e.j.s.high ≤ T := by
    unfold T
    rw [add_assoc]
    refine add_le_add le_rfl ((add_le_add (settle_cap e.j.s) le_rfl).trans ?_)
    rw [←add_one_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
  have pos : 0 < e.j.s.Q := by have := (stages e.j.s).1;omega
  have up : Fourteen.up e.j.M e.j.h o T := by
    intro u low high
    have start : b ≤ u := le_self_add.trans (le_of_add_le_add_right (price.trans high))
    have f : e.j.present (Nineteen.place e.j.s o 0) u :=
      ((w.young u ⟨start,low⟩).1.2.2 0 pos).1
    simpa only [Nineteen.place,Nat.cast_zero,zero_mul,add_zero] using f
  have checked : Fourteen.observed e.j.M e.j.h o T :=
    fun _ lt _ => dayGuard (j:=e.j) e.waiting.1 w.near.inside
      ((lt.trans w.run.2.2.1).trans le_self_add)
  obtain ⟨v,budget,lag,tick⟩ := Fourteen.last_switch e.j.ok.2 up checked
    (le_add_self.trans price)
  have on := le_of_add_le_add_right (price.trans lag.le)
  have later : b ≤ v := le_self_add.trans on
  have stamp : switch e.j.h (Nineteen.place e.j.s o 0) v := by simpa [Nineteen.place]
  refine ⟨v,⟨on,budget⟩,⟨⟨0,pos,stamp⟩,dry (e:=e) w.near (budget.trans w.run.2.2.1),
    (w.young v ⟨later,budget⟩).1.cohort⟩,?_⟩
  exact fun t l h => w.young t ⟨le_of_add_le_add_right (on.trans h),l.trans budget⟩

end Ripe

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
