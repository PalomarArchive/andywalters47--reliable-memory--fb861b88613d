module

public import Gacs.Paper.Frontier.DuetCaptureLag

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

variable {s : Six.Schedule (completed e).window} {d f : ℕ}
variable {scar : Fin 2 → ℕ}

open Seventeen.Locus Gap15 Cradle.Splice

open Stage.Doom
variable {a b c w z : Time}

open Cradle Cradle.Glass Ribbon Start.LiftSlot RS
variable {o : ℤ} {dye : Bool}

variable {y : ℤ} {l : Fin 3}

theorem birthSide (birth : j.startNear o t) {w : Time} (stop : w ≤ t)
    {i : ℕ} (on : i < j.s.Q) {x : ℤ}
    (near : 100*|x-Nineteen.place j.s o i| ≤ 9*(j.s.next.B:ℤ))
    (date : z ≤ w+3*j.s.high) (hurt : j.h x z ∈ j.L.L.bad) :
    hitAt j.s j.L j.h o 0 false x z := by
  have pos := (limits j.s.next).2.2.1.trans_le (limits j.s.next).2.2.2.1
  have scale : 4*j.s.high ≤ j.s.next.high := le_add_self.trans (Stage.Closed.look_margin _)
  refine ⟨protected_pitch on (by rw [sub_self,abs_zero];exact_mod_cast (limits j.s).2.1) near,
    ⟨by positivity,?_⟩,hurt⟩
  have short : 3*j.s.high ≤ j.s.next.high :=
    (mul_le_mul_of_nonneg_right (by norm_num : (3:Time) ≤ 4) zero_le).trans scale
  rw [zero_add]
  refine date.trans ((add_le_add (stop.trans birth.1) short).trans ?_)
  rw [←two_mul]
  exact mul_le_mul_of_nonneg_right (by norm_num) zero_le

theorem remote (birth : j.startNear o t) :
    ∃ i < j.s.Q, deepPast j.s j.L j.h (Nineteen.place j.s o i) t := by
  by_cases seen : ∃ y v, hitAt j.s j.L j.h o 0 false y v
  · obtain ⟨y,v,hit⟩ := seen
    have open₀ := birth.2
    obtain ⟨i,on,safe⟩ := farEnd j.s o y
    refine ⟨i,on,?_⟩
    intro z near w date _ bad
    have damage := birthSide birth le_rfl on near date bad
    refine safe z near (Twenty.grouped (s:=j.s) j.r j.h open₀ hit damage ?_).1
    have l := Ten.in_I.mp hit.1
    have r := Ten.in_I.mp damage.1
    simp only [Bool.false_eq_true,ite_false] at l r
    rw [abs_lt]
    omega
  have size := (stages j.s).1
  have pos : 0 < j.s.Q := by omega
  exact ⟨0,pos,fun x near w date _ bad => seen ⟨x,w,birthSide birth le_rfl pos near date bad⟩⟩

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

