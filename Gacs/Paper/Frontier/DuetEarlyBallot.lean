module

public import Gacs.Paper.Frontier.DuetLoneOwner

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

/-- No prior print, clean launch, work or sources are assumed.
On this opening branch the earlier physical writer is genuine even
if membership at the intermediate inspection is observed only once. -/
theorem earlyBallot : EarlyBallot := by
  intro g j e wet init s hit early
  have full := fullArc e wet init s hit
  obtain ⟨a,u,v,t,_,back,fee,_,time,_,which⟩ := heritage e init (backArc g e wet init s hit)
  have units : (1:Time) ≤ j.s.Q :=
    by exact_mod_cast (show 1 ≤ j.s.Q by have := (stages j.s).1;omega)
  have last : t+3*j.s.high ≤ e.u := by
    rw [←time]
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      ((by norm_num : (3:Time) ≤ 500).trans (le_mul_of_one_le_right zero_le units)) zero_le) _
  rcases which with ⟨y,w,when,mem⟩|⟨d,stamp⟩
  · have stop := (add_le_add_left when.2 _).trans last
    obtain ⟨h,k,low,ballot⟩ := loneOwner e init full early stop mem
    exact ⟨h,k,low.trans (le_self_add.trans stop),ballot⟩
  have hold : a+j.s.high < u :=
    lt_of_le_of_lt (add_le_add_right (le_mul_of_one_le_left zero_le
      (by norm_num : (1:Time) ≤ 267)) _) back
  have endU := (add_le_add_left (le_self_add.trans fee.le) _).trans last
  refine ⟨u,d,?_,datedBallot e init full hold endU stamp (fun _ _ _ => early.trans le_add_self)⟩
  rw [←time,←fee]
  unfold oldLag
  exact le_of_eq (by ring)

#print axioms earlyBallot

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

