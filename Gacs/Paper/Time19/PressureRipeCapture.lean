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
public import Gacs.Paper.Time19.PressureRipeFirst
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

theorem capture : Capture := by
  intro g e o b w
  have room : 900000000001*e.j.s.high ≤ e.j.s.next.high := by
    have high : 900000000001 ≤ hiFactor e.j.s.plan.R e.j.s.n := by
      have wide := wideQ e
      have p := (period_factors e.j.s.plan.large e.j.s.n).2
      have r := Nat.mul_le_mul_right e.j.s.Q (show 1 ≤ e.j.s.plan.R from le_trans (by decide) (huge g))
      change _ = _ + e.j.s.plan.R*e.j.s.Q at p
      omega
    have limit : 900000000001*Eleven.upper e.j.s.plan.R e.j.s.n ≤ Eleven.upper e.j.s.plan.R (e.j.s.n+1) := by
      rw [mul_comm 900000000001]
      exact Nat.mul_le_mul_left _ high
    change 900000000001*(Eleven.upper e.j.s.plan.R e.j.s.n:Time) ≤
      (Eleven.upper e.j.s.plan.R (e.j.s.n+1):Time)
    exact_mod_cast limit
  obtain ⟨v,⟨start,budget⟩,cand,young⟩ := w.recent
  obtain ⟨a,before,last,cap,_⟩ := first_packet e.j.gridline w.first.1 w.first.2
    (le_self_add.trans start) (budget.trans (add_le_add_right room b)) cand young
  have bounds : a ∈ Set.Icc b (b+900000000001*e.j.s.high) := ⟨before,last.trans budget⟩
  exact ⟨a,bounds,w.written bounds,cap⟩

theorem Window.fresh (w : Window e o b) (history : backed e b)
    (range : v ∈ Set.Icc b (b+900000000001*e.j.s.high)) (old : Written e o v) : Fresh e o v := by
  obtain ⟨k,site,d,cross⟩ := w.last
  refine ⟨old,le_trans history range.1,k,site,?_⟩
  let lag := 500*(e.j.s.Q:Time)*e.j.s.high
  have early : e.stop + lag ≤ v :=
    le_trans (add_le_add_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num : (500:Time) ≤ 1033) zero_le) zero_le) _)
      (le_trans history range.1)
  have paid : v-lag+lag = v := tsub_add_cancel_of_le (le_add_self.trans early)
  have lo : e.stop ≤ v-lag := le_of_add_le_add_right (early.trans_eq paid.symm)
  have H : 0 < e.j.s.high := e.j.M.P.pos.trans_le e.j.M.P.ordered
  have bill : 900000000001*e.j.s.high < lag :=
    mul_lt_mul_of_pos_right (by
      exact_mod_cast (show 900000000001 < 500*e.j.s.Q by have := wideQ e;omega)) H
  have hi : v-lag < b := lt_of_add_lt_add_right
    (paid.trans_lt (range.2.trans_lt (add_lt_add_right bill b)))
  exact (cross.site (v-lag) ⟨lo,hi.le.trans le_self_add⟩).2.2.1 hi

end Ripe

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
