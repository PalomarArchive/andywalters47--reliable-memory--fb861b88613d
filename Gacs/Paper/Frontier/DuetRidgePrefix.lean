module

public import Gacs.Paper.Frontier.DuetRidgeSlices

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
open Fifteen Seventeen
namespace Ridge
variable {x X O Y : ℤ} {D : Bool} {p q : Time}

theorem onLine {n : ℕ} (first : belonging j.A O x q) (last : belonging j.A O y u)
    (dist : |y-x| ≤ (n:ℤ)*j.s.B) : Near j.s x y n := by
  let k := addrAt j.A ⟨y,u⟩ - addrAt j.A ⟨x,q⟩
  have base : y - addrAt j.A ⟨y,u⟩*j.s.B = x - addrAt j.A ⟨x,q⟩*j.s.B :=
    last.1.trans first.1.symm
  have step : y - x = k*j.s.B := by
    unfold k
    rw [sub_mul]
    linarith only [base]
  refine ⟨k,?_,by linarith only [step]⟩
  have width : 0 < (j.s.B:ℤ) := by exact_mod_cast (limits j.s).2.1
  apply le_of_mul_le_mul_right _ width
  rw [step,abs_mul,abs_of_pos width] at dist
  exact dist

theorem prefixHome (r : Patch (g:=g) j o X a w t)
    (near : Near j.s X x 500) (range : q ∈ Set.Icc w t)
    (short : q ≤ w+4000000000*j.s.high) (yes : belonging j.A O x q) :
    O = o := by
  have funds := Gap15.affordable (s:=j.s) (room_of_width j.s (Assembly.receiver.room g))
  have law := j.protocol funds
  let P := {y | Near j.s X y 700}
  have scan (y) (on : y ∈ P) : Seventeen.Locus.Column j.A y w q :=
    sectionOf (j:=j) (r.sc _ on).1 (le_self_add.trans r.start.le) range.2
  have budget : q ≤ w+attribSpan j.s :=
    range.2.trans (r.span.trans (add_le_add (le_self_add.trans r.start.le)
      (le_self_add.trans (inside_full j.s))))
  have slack := law.table.budget.safeAge
    (show budgetJ j.s ≤ splitYears + 2*lossJ j.s by unfold lossJ; omega)
  obtain ⟨k⟩ := Seventeen.Locus.trace law j.clearClock j.orders scan yes
    range.1 le_rfl (within_J budget) slack
  have cheap : k.paid = 0 := by
    by_contra! nonzero
    have one : (1:Time) ≤ k.paid := by exact_mod_cast (show 1 ≤ k.paid by omega)
    have price : (Gap15.Boundary.clearDelay:Time)*j.s.low ≤ 4000000000*j.s.high :=
      (le_mul_of_one_le_left zero_le one).trans (le_of_add_le_add_left (k.timePaid.trans short))
    rw [show Gap15.Boundary.clearDelay = 18195485088 by decide] at price
    have ratio := (limits j.s).2.2.2.2
    have pos := (limits j.s).2.2.1
    rify at price ratio pos
    linarith only [price,ratio,pos]
  have bound := k.expenditure.2
  rw [cheap,zero_mul,add_zero,show healSpan = 43 by decide] at bound
  have close := onLine (j:=j) yes k.mem (n:=43) bound
  have same := extend (j:=j) (n:=700) near close (by decide)
  exact memberHome r same ⟨k.dates.1,k.dates.2.trans range.2⟩ (k.stop same) k.mem

end Ridge

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

