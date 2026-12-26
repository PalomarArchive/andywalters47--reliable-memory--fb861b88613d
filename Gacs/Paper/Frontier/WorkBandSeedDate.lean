module

public import Gacs.Paper.Frontier.WorkBandTogether

/-! §19.5. The actual directly clean observation cannot start before its two warm dwells and the one dwell of protective history. Neither a long-wait witness nor initial occupancy is needed. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Fourteen Fifteen
open Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}


namespace Cycle

open Stage.Pending
variable (j : Stage D δ) (e : j.Task)
  (room : Lift21.wideEnough ≤ j.s.plan.R) (init : j.startBirth)
  (clear : e.clearWork)
include room init clear

theorem fundedStart : 3*j.s.high ≤ e.u := by
  by_contra! young
  have big := room_of_width _ room
  have lower := (Twenty.first j.r j.h e.event).1
  have upper : e.u ≤ e.a+2*j.s.next.high := e.event.2.2.1.1.le.trans e.event.2.2.2
  have ready : Nineteen.reserve j.s j.L j.h e.x e.u :=
    reserve_search big clear lower upper le_rfl le_self_add le_rfl le_self_add
  have on : 0 < j.s.Q := by have := (stages j.s).1;omega
  have small : e.u ≤ 300000000002*j.s.high :=
    young.le.trans (mul_le_mul_of_nonneg_right (by norm_num) zero_le)
  apply j.early_stamp init big e.before.1.2.2 on _ small
  intro z inside u time _ bad
  exact ready u (young.trans_le
    ((mul_le_mul_of_nonneg_right (show (3:Time) ≤ 56000001 by norm_num) zero_le).trans
      le_add_self)) time ⟨z,Nineteen.test_interior on inside,bad⟩

theorem intermediate (row : Nineteen.cohort j.r j.h e.x e.v) :
    ∃ t ∈ Set.Ioo e.u e.v, ¬j.belowAt e.x (j.s.Q/2) t := by
  have endAt := terminal j e room init clear row
  have safe : protectedReads j.r j.h := fun _ _ =>
    Nineteen.transparent j.r j.h j.gridline j.ground.regular
      (j.guarded_handover room init)
  have paid : 0 < Nineteen.lookback j.s := by
    have := (stages j.s).1
    have := (scales_pos j.s.plan.large j.s.n).2.2
    unfold Nineteen.lookback
    positivity
  have here := Twenty.captured_first j.gridline safe e.openAt e.event
  have cap := Twenty.captured_final j.gridline safe e.openAt e.event (z:=e.v)
    ⟨le_rfl,lt_add_of_pos_right _ (by positivity),endAt,fun _ h k => (h.not_ge k).elim⟩
  have order := e.event.2.2.1.1
  have stop : e.v ≤ e.u+2*j.s.next.high :=
    e.event.2.2.2.trans (add_le_add_left (Twenty.first j.r j.h e.event).1 _)
  have link := covers_end j.gridline here order.le stop
    (fun _ p => (beforeNext j e p).symm ▸ e.event.2.1) endAt
  obtain ⟨t,l,r,_,_,_,old⟩ := another_capture j.gridline here cap order link.2.2.2
  refine ⟨t,⟨l,r⟩,?_⟩
  change 4*j.s.U ≤ 4*(stateRow j.r j.h e.x t (j.s.Q/2)).age.val + 3*j.s.Q at old
  unfold belowAt
  omega

end Cycle

end
end Gacs.Paper.Frontier.WorkBand
