module

public import Gacs.Paper.Frontier.DuetPriorGoal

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

/-- Retain the structural commitment irrespective of the last decoded kind. -/
theorem linkedPrior (init : j.startBirth) (previous : Prior e) :
    ∃ w z, Linked e w z := by
  obtain ⟨n,k,w,eq,last,pick⟩ := previous
  have first := Post.firstCut (Ribbon.receiver305 g) j e (Assembly.receiver.room g) init
  have endAt : (n:Time) < e.u := lt_of_lt_of_eq (lt_add_one _) eq
  have before := pick.1.2.1.trans (last.1.trans endAt.le)
  have chain : linkedDates j.r j.h e.x w e.u := by
    intro b h
    rcases le_or_gt b (n:Time) with early|late
    · obtain ⟨z,a,q⟩ := pick.recent j.gridline last h.1 early
      exact ⟨z,q.1.2.1,a.1,a.2.1,a.2.2.1⟩
    rcases lt_or_eq_of_le h.2 with low|rfl₀
    · have due : e.u ≤ k+Nineteen.lookback j.s := by
        obtain ⟨i,rfl⟩ := grid_candidate j.r j.h e.x j.gridline last.2.2.1
        have step := last.2.1
        rw [←Nat.cast_add] at step
        rw [←eq,←Nat.cast_succ,←Nat.cast_add]
        exact Nat.cast_le.mpr (Nat.succ_le_of_lt (Nat.cast_lt.mp step))
      exact ⟨k,pick.1.2.1,last.1.trans late.le,low.trans_le due,last.2.2.1⟩
    rw [rfl₀]
    have pos : 0 < (Nineteen.lookback j.s:Time) := by
      have q : 0 < j.s.Q := by have := (stages j.s).1;omega
      have h := (scales_pos j.s.plan.large j.s.n).2.2
      unfold Nineteen.lookback
      positivity
    exact ⟨e.u,before,le_rfl,lt_add_of_pos_right _ pos,first.1⟩
  obtain ⟨z,l,r,_,_,row,high⟩ := another_capture j.gridline pick.1.1 first
    (pick.1.2.1.trans_lt (last.1.trans_lt endAt)) chain
  refine ⟨w,z,pick.1.1,l,r,high,row,chain,?_,?_⟩
  · intro v after order capture
    obtain ⟨i,day⟩ := grid_candidate j.r j.h e.x j.gridline capture.1
    have vn : v ≤ n := by
      rw [day,←eq,←Nat.cast_succ,Nat.cast_lt] at order
      rw [day,Nat.cast_le]
      exact Nat.le_of_lt_succ order
    have vk : v ≤ k := le_of_not_gt fun later => last.2.2.2 _ later vn capture.1
    exact after.ne ((pick.earlier after.le vk).unique capture.self)
  rw [←eq]
  apply add_lt_add_left
  exact last.2.1.trans_le (add_le_add_left pick.1.2.2.1 _)



theorem findCut : FindCut := by
  intro g j e wet init s strike previous
  obtain ⟨w,z,prior⟩ := linkedPrior init previous
  have clean := prior.dry wet init s strike
  suffices cost : 3*j.s.high ≤ w by
    obtain ⟨p,b,eq,_,fin,go⟩ := prior.swept wet s cost clean
    exact ⟨w,z,b,prior,cost,clean,fin,p,eq,go⟩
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


/-- The previous complete run with its actual entry, crossing, and duration. -/
theorem Cut.stretch {w z b : Time} (c : Cut e w z b) :
    Stretch j e.x (seedAt j.s w) b (j.s.Q/2) := by
  obtain ⟨p,eq,go⟩ := c.active
  have room := room_of_width j.s (Assembly.receiver.room g)
  have opening := (c.link.prev.2.1 _ (le_self_add.trans (seed_date c.cost).le)
    (seed_date c.cost).ge).2.opening
  rw [← eq] at opening ⊢
  exact ⟨(p.body (Gap15.affordable room) go.1.2).localize,
    room,opening,go.1.2.2.1,go.2.2⟩

#print axioms findCut

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

