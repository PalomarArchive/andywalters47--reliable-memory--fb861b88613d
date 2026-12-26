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
public import Gacs.Paper.Time19.PressureRipeGuard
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

def lineUp (e : Round g) (o : ℤ) (t : Time) :=
  ∀ i < e.j.s.Q, e.j.present (Nineteen.place e.j.s o i) t ∧
    Twelve.index (stateRow e.j.r e.j.h o t i).toHead = i

theorem Written.row (r : Written e o v) (lo : e.stop ≤ t) (hi : t ≤ v) : lineUp e o t := by
  intro i site
  obtain ⟨d,intact⟩ := r.2.2.2
  obtain ⟨u,p⟩ := intact i site
  obtain ⟨addr,_,germ,member⟩ := p.site t ⟨lo,hi⟩
  constructor
  · apply ((installed g).present _ _).mpr
    change (stateRow e.j.r e.j.h o t i).kind ≠ .vac
    rcases lt_or_ge t u with h|h
    · rw [germ h];decide
    rw [member h];decide
  · unfold Twelve.index
    rw [addr]
    change (i:ℤ) % (e.j.s.Q:ℤ) = i
    exact Int.emod_eq_of_lt (by omega) (by omega)

theorem occupied (r : Nineteen.cohort e.j.r e.j.h o t) : lineUp e o t :=
  fun i site => ⟨(r.2 i site).1,r.1.2 i site⟩

theorem apart (l : lineUp e o t) (r : lineUp e y t) (before : o < y) :
    o+(e.j.s.next.B:ℤ) ≤ y := by
  by_contra! small
  rw [(limits e.j.s).1,Nat.cast_mul] at small
  obtain ⟨i,j,prior,close⟩ := locate (X:=e.j.s.Q) (limits e.j.s).2.1 before.le small
  have q : 0 < e.j.s.Q := by have := (stages e.j.s).1;omega
  have left := (l i j).1
  have right := (r 0 q).1
  have zero : Nineteen.place e.j.s y 0 = y := by simp [Nineteen.place]
  rw [zero] at right
  have eq : Nineteen.place e.j.s o i = y := by
    by_contra ne
    exact close.not_ge (e.j.ground.regular.legal t _ _ left right (lt_of_le_of_ne prior ne))
  have leftI := (l i j).2
  have rightI := (r 0 q).2
  have eq' : stateRow e.j.r e.j.h o t i = stateRow e.j.r e.j.h y t 0 :=
    congrArg (fun z => e.j.r.state (e.j.h z t)) (eq.trans zero.symm)
  have n : i = 0 := by
    have eq'' : (i:ℤ) = (0:ℕ) := leftI.symm.trans
      ((congrArg (fun z : Cell e.j.s => Twelve.index z.toHead) eq').trans rightI)
    omega
  simp [Nineteen.place,n] at eq
  exact before.ne eq

theorem Written.only (r : Written e o v) : unobstructed e.j.r e.j.h o v := by
  rintro _ ⟨y,ne,close,live⟩
  obtain ⟨t,prev,_⟩ := proposal_actual e.j.r e.j.h e.j.gridline live
  have low := le_of_add_le_add_right (r.2.1.trans prev.2.1.le)
  have here := r.row low prev.1
  have there := occupied (e:=e) prev.2.2.1.2.2
  change |y-o| < (e.j.s.next.B:ℤ) at close
  rw [abs_lt] at close
  rcases lt_or_gt_of_ne ne with h|h
  · have := apart there here h;omega
  have := apart here there h;omega

end Ripe

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
