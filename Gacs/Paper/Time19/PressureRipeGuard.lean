module

public import Gacs.Paper.Frontier.CradleBoundary
public import Gacs.Paper.Frontier.CradleRead
public import Gacs.Paper.Lift21.Scored
public import Gacs.Paper.Time19.Funded
public import Gacs.Paper.Time19.PressureReadAfter
public import Gacs.Paper.Frontier.CorridorCover
public import Gacs.Paper.Frontier.CorridorGoal
public import Gacs.Paper.Frontier.CorridorInk
public import Gacs.Paper.Time19.PressureRipeFreshGoal
public import Gacs.Paper.Time19.PressureRipeGoal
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

theorem clearI (space : Chase.near (installed g).plan e.j.n e.x o)
    (zone : y ∈ Ten.I e.j.s.next.B o false) :
    inner (installed g).plan e.j.n e.x y := by
  have z := Ten.in_I.mp zone
  have w : (e.j.s.next.B:ℤ) = big (installed g).plan e.j.n := rfl
  simp only [Bool.false_eq_true,ite_false,w] at z
  unfold Chase.near at space
  unfold inner
  omega

theorem dry (space : Chase.near (installed g).plan e.j.n e.x o)
    (endAt : v ≤ byFinish (installed g).plan e.j.n) :
    unhurt e.j.s e.j.L e.j.h o v := by
  intro y zone a first _ bad
  have central := clearI (e:=e) space zone
  have own : y ∈ Ten.I e.j.s.B y true := by
    rw [Ten.in_I]
    have pos := (limits e.j.s).2.1
    simp only [ite_true]
    omega
  obtain ⟨l,r⟩ := central.wide y own
  have done : a ≤ endDate (installed g).plan e.j.n :=
    first.trans ((add_le_add_right (mul_le_mul_of_nonneg_right
      (by norm_num : (3:Time) ≤ 6) zero_le) v).trans (reserveSpan _ _ endAt))
  refine e.waiting.1.clean y l r a done ?_ ?_
  · exact (show (endDate (installed g).plan e.j.n:Time) <
      Ysize (installed g).plan e.j.n*H (installed g).plan e.j.n by
        unfold H
        exact_mod_cast paidToZero (installed g).plan e.j.n).trans_le le_add_self
  rw [← e.waiting.1.level.1.2,Ten.damage_iff]
  exact bad

theorem clean (space : Chase.near (installed g).plan e.j.n e.x o)
    (endAt : v ≤ byFinish (installed g).plan e.j.n) :
    ¬Nineteen.marked e.j.s e.j.L e.j.h o v := by
  intro impact
  have pos := (limits e.j.s.next).2.1
  have own : o ∈ Ten.I e.j.s.next.B o false := by
    rw [Ten.in_I]
    simp only [Bool.false_eq_true,ite_false]
    omega
  have unit : 0 < Fifteen.splitT Fifteen.paidIsland e.j.s.high := by
    have big : 0 < e.j.s.high := e.j.M.P.pos.trans_le e.j.M.P.ordered
    exact lt_of_lt_of_le (by positivity : 0 < 6*e.j.s.high) (splitLong e.j.s)
  exact dry (e:=e) space endAt o own v le_self_add (lt_add_of_pos_right _ unit)
    ((Ten.damage_iff _ _ _ _).mp impact.1)

end Ripe

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
