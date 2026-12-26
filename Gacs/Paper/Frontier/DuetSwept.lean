module

public import Gacs.Paper.Frontier.DuetCross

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

/-- A predecessor whose last high row was recorded must have reached
the decision age no later than the protected cutoff. -/
theorem Linked.swept {w z : Time} (l : Linked e w z) (wet : e.Struck)
    (s : Six.Schedule (completed e).window) (start : 3*j.s.high ≤ w)
    (dry : j.clearBand e.x (leadIn j.s w) (e.u-18*j.s.high)) :
    ∃ (p : j.Pending) (b : Time), p.y = e.x ∧ b ≤ z ∧
      b+18*j.s.high ≤ e.u ∧ p.atDecision w b := by
  have room := room_of_width j.s (Assembly.receiver.room g)
  have funds := Gap15.affordable room
  have seed := seed_date start
  have far : w < e.u-18*j.s.high := by
    by_contra! small
    apply l.highBefore s start dry le_rfl l.step.le
      (l.next.le.trans (tsub_le_iff_right.mp small))
    intro t d
    obtain ⟨row,low⟩ := l.prev.2.1 t d.2 (seed.ge.trans (add_le_add_left d.1 _))
    refine ⟨row,?_⟩
    change 4*(stateRow j.r j.h e.x t (j.s.Q/2)).age.val ≤ 3*j.s.Q at low
    have := (Ballot.margin j.s room).1
    have := (stages j.s).2.2.2
    unfold belowAt
    omega
  let c := min z (e.u-18*j.s.high)
  have wc : w ≤ c := le_min l.step.le far.le
  have before : c ≤ z := min_le_left _ _
  have ends : c ≤ e.u-18*j.s.high := min_le_right _ _
  have cost : 18*j.s.high ≤ e.u := le_of_not_gt fun bad => by
    rw [tsub_eq_zero_of_le bad.le] at far
    exact not_lt_of_ge zero_le far
  have budget : c+18*j.s.high ≤ e.u :=
    (add_le_add_left ends _).trans_eq (tsub_add_cancel_of_le cost)
  obtain ⟨p,eq⟩ := watchNow wet s
  have prev : captures j.r j.h p.y w := by rw [eq];exact l.prev
  have over : j.clearBand p.y (leadIn j.s w) c := by
    rw [eq]
    exact fun x near t lo hi => dry x near t lo (hi.trans (add_le_add_left ends _))
  rcases p.sweep funds (Assembly.receiver.room g) prev start wc over with run|⟨b,bc,go⟩
  · have strip := p.body funds run.2
    by_cases atEnd : j.belowAt p.y (j.s.Q/2) c
    · have short : z ≤ c+18*j.s.high := by
        unfold c
        rcases le_total z (e.u-18*j.s.high) with a|a
        · rw [min_eq_left a];exact le_self_add
        rw [min_eq_right a,tsub_add_cancel_of_le cost]
        exact l.next.le
      apply False.elim
      apply l.highBefore s start dry wc before short
      intro t d
      rw [← eq]
      refine ⟨strip.rows t d,?_⟩
      rcases d.2.eq_or_lt with h|h
      · exact h.symm ▸ atEnd
      exact strip.low t ⟨d.1,h⟩
    have entry := p.from_capture room prev start wc
    have long := strip.reached run.2.2.1 (entry.2.2.2.2 _ ⟨le_self_add,le_rfl⟩) atEnd
    exact ⟨p,c,eq,before,budget,run,long,atEnd⟩
  exact ⟨p,b,eq,bc.trans before,(add_le_add_left bc _).trans budget,go⟩

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

