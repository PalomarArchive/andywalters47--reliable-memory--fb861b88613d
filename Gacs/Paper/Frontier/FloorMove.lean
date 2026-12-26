module

public import Gacs.Paper.Frontier.FloorDate

/-! A sender's previous capture, together with the wide centre guard,
determines its decoded letter at every intermediate date. This includes
offset senders and makes no next-level reliability assumption. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime.Floor
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Stage Stage.Ballot Stage.Pending Loading Loading.Post

variable (g : Goal) (j : Stage (Assembly.receiver.design g) g.val)

variable (e : j.Task) {y : ℤ} {v c t q : Time} {d : Bool}

theorem guardSide (wide : Twenty.guarded j.r j.h e.x e.a true)
    (near : Ten.nearSide j.s.next.B e.x d y) :
    Twenty.guarded j.r j.h y e.a false := by
  rintro t active ⟨z,reach,bad⟩
  apply wide t active
  refine ⟨z,?_,bad⟩
  change z ∈ Ten.I j.s.next.B y false at reach
  change z ∈ Ten.I j.s.next.B e.x true
  rw [Ten.in_I] at reach ⊢
  cases d <;> simp only [Ten.nearSide,Bool.false_eq_true,ite_false,ite_true] at near reach ⊢
    <;> omega

/-- The observation at q supplied a real packet chosen at c. The row
stamp at the earlier read t need not be the most recent stamp at q. -/
theorem samePacket (init : j.startBirth) (wide : Twenty.guarded j.r j.h e.x e.a true)
    (near : Ten.nearSide j.s.next.B e.x d y)
    (stamp : last j.r j.h y v q) (packet : currentWord j.r j.h y c v)
    (time : t ∈ Set.Ioo e.u e.v) (qt : q ∈ Set.Ioo e.u e.v)
    (low : c ≤ t) (high : t ≤ q) :
    decoded j.r j.h y t = decoded j.r j.h y q := by
  have safe : protectedReads j.r j.h :=
    fun _ _ => Nineteen.transparent j.r j.h j.gridline j.ground.regular
      (j.guarded_handover (Assembly.receiver.room g) init)
  have watch := guardSide g j e wide near
  have paid : 0 < Nineteen.lookback j.s := by
    have := (stages j.s).1
    have := (scales_pos j.s.plan.large j.s.n).2.2
    unfold Nineteen.lookback
    positivity
  have ok (u : Time) (now : u ∈ Set.Ioo e.u e.v) :=
    Twenty.read_prior j.r j.h safe watch
      ((Twenty.first j.r j.h e.event).1.trans now.1.le)
      (now.2.le.trans e.event.2.2.2) u le_rfl (lt_add_of_pos_right _ (by exact_mod_cast paid : (0:Time) < Nineteen.lookback j.s))
  obtain ⟨z,hit,held⟩ := packet.recent j.gridline stamp low high
  rw [Nineteen.at_last j.r j.h j.gridline hit (ok t time).1 (ok t time).2,
    Nineteen.at_last j.r j.h j.gridline stamp (ok q qt).1 (ok q qt).2]
  exact (Nineteen.retained_at j.gridline held).trans
    (Nineteen.retained_at j.gridline packet).symm

/-- The adjacency flag is determined by geometry, even across a gap.
The wide guard excludes intervening bad sites. -/
theorem located (wide : Twenty.guarded j.r j.h e.x e.a true)
    (near : Ten.nearSide j.s.next.B e.x d y) (time : t ∈ Set.Ioo e.u e.v)
    (here : j.U.L.present (decoded j.r j.h y t)) :
    Ten.port j.U.L j.s.next.B (atTime (decoded j.r j.h) t) e.x d =
      (decoded j.r j.h y t, decide (y = Ten.shift e.x d j.s.next.B ∧
        j.U.L.fits (decoded j.r j.h e.x t) (decoded j.r j.h y t))) := by
  have me : j.U.L.present (decoded j.r j.h e.x t) :=
    (beforeNext j e ⟨time.1.le,time.2⟩).symm ▸ e.event.2.1
  have active : Ten.active j.s.next.high e.a t := by
    have cap : e.v ≤ e.a+2*j.s.next.high := e.event.2.2.2
    exact ⟨((Twenty.first j.r j.h e.event).1.trans_lt time.1).trans_le le_self_add,
      (time.2.le.trans cap).trans (add_le_add le_rfl (by gcongr;norm_num))⟩
  apply Ten.port_of_neighbor j.U.L ((Nineteen.regular j.r j.h j.gridline).legal t) (y:=y)
  exact ⟨me,here,near,fun z between bad =>
    wide t active ⟨z,Ten.reach near (.inr between),bad⟩⟩

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime.Floor
