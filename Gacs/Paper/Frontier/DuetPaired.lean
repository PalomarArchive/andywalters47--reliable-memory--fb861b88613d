module

public import Gacs.Paper.Frontier.DuetLinkedDry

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

theorem pairedSource : PairedSource := by
  intro g j e wet init s strike previous
  obtain ⟨w,z,prior⟩ := linked init previous
  have clean := prior.dry wet init s strike
  refine ⟨w,z,prior,?_,clean⟩
  have born := Duet.lag e init (backArc g e wet init s strike)
  have size := (stages j.s).1
  have room := room_of_width j.s (Assembly.receiver.room g)
  have pos := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have cover : 24*j.s.high ≤ e.u :=
    (mul_le_mul_of_nonneg_right
      (show (24:Time) ≤ 1200*j.s.Q by exact_mod_cast (show 24 ≤ 1200*j.s.Q by omega))
      zero_le).trans born.le
  by_contra! small
  rw [leadIn,tsub_eq_zero_of_le small.le] at clean
  have on : 0 < j.s.Q := by omega
  apply j.early_stamp init room prior.prev.1.2.2 on _
    (small.le.trans (mul_le_mul_of_nonneg_right (by norm_num) zero_le))
  intro y near v low _ bad
  have place := Ten.in_I.mp (Nineteen.test_interior on near)
  simp only [Bool.false_eq_true,ite_false] at place
  have early : v ≤ e.u-18*j.s.high := by
    apply le_tsub_of_add_le_right
    rify at cover low small ⊢
    linarith only [cover,low,small]
  exact clean y (by unfold Stage.reach;omega) v (by positivity) (early.trans le_self_add) bad

#print axioms pairedSource

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

