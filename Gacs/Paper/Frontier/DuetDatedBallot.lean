module

public import Gacs.Paper.Frontier.DuetRecentPass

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

theorem datedBallot : DatedBallot := by
  intro g j e a u radius dye init arc warm finish full fresh
  let A := Ribbon.receiver305 g
  have funds := affordable (room_of_width j.s (Assembly.receiver.room g))
  obtain ⟨v,prior,paid,row⟩ := recentPass e init arc warm finish full fresh
  have units : (1:Time) ≤ j.s.Q :=
    by exact_mod_cast (show 1 ≤ j.s.Q by have := (stages j.s).1;omega)
  have endAt := finish
  have survey (b t : Time) (first : v ≤ b) (last : t ≤ u)
      (size : t ≤ b+reachSpan j.s) (start : v+1 ≤ t) :
      Cradle.Splice.Survey j e.x b t := fun i on =>
    ⟨arc t ((add_le_add_left last _).trans endAt)
      (paid.trans (add_le_add_left start _)) i on,row.floor.trans first,size⟩
  have unit : 1 ≤ j.s.high := by
    unfold Level.high
    exact_mod_cast (show 1 ≤ Eleven.upper j.s.plan.R j.s.n from
      (scales_pos j.s.plan.large j.s.n).2.2)
  have allowance : 268*j.s.high ≤ reachSpan j.s :=
    mul_le_mul_of_nonneg_right ((by norm_num : (268:Time) ≤ 10000000).trans
      (le_mul_of_one_le_right zero_le units)) zero_le
  have book : Studio j e.x v u dye := by
    refine ⟨row,?_⟩
    intro i site t atTime
    have hi := max_le atTime.2 prior
    have cap : max t (v+1) ≤ t+reachSpan j.s := by
      refine max_le le_self_add (add_le_add atTime.1 ?_)
      exact unit.trans ((le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 268)).trans allowance)
    have search := survey t _ atTime.1 hi cap (le_max_right _ _)
    exact (search.site (l:=(i:ℤ)) (by unfold innerAddr;omega)).2 t ⟨le_rfl,le_max_left _ _⟩
  refine ⟨v,book,Cradle.Glass.two A j book funds ?_⟩
  intro b t opens pay stop
  rw [←pay] at stop ⊢
  exact survey b _ opens stop (add_le_add_right allowance _)
    (add_le_add opens (unit.trans (le_mul_of_one_le_left zero_le (by norm_num))))

#print axioms datedBallot

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

