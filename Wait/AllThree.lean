module

public import Wait.RowFlag

/-! CLAUDE_1, 23 December 2026. §§19.3–6, 20.2. If none of the three passes is struck, all three read the same
input, wherever a strike falls between them. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 4300
set_option maxHeartbeats 2300000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow}
    {s : Six.Schedule e}

/-- A strike that misses the first pass but comes no earlier than its start comes after it. -/
theorem calm_before (s : Six.Schedule e) (dry : ¬risk e (s.ca 0) (s.cb 0))
    (hit : risk e (s.ca 0) (s.cb 2)) : ∀ lo, ¬risk e lo (s.cb 0) := by
  rintro lo ⟨v,hv,vt,_⟩
  obtain ⟨u,hu,_,ul⟩ := hit
  have late : s.cb 0+3*j.s.high < u := by
    by_contra! top
    exact dry ⟨u,hu,top,ul⟩
  have soon : v+60000000*j.s.high < s.ca 0 := by
    by_contra! low
    exact dry ⟨v,hv,vt,low⟩
  have near := (abs_lt.mp (Twenty.brief j.r j.h e.guarded hu hv)).2
  have order := (s.compute 0).order
  rw [← NNReal.coe_lt_coe] at late soon order
  push_cast at late soon order
  linarith only [near,late,soon,order,NNReal.coe_nonneg j.s.high]

/-- The side flags of passes 0 and 2 agree if the copies agreed at pass 0. -/
theorem pin_of_equal {x : Record e 0} {z : Record e 2} (equal : EqualTags e s)
    (hx : fitsSix e s 0 x) (hz : fitsSix e s 2 z) : z.vote.pin = x.vote.pin := by
  funext d
  obtain ⟨b,l,m,r⟩ := equal x hx d
  have maj : ∀ a b : Bool, Live.majority a a b = a ∧ Live.majority a b a = a ∧ Live.majority b a a = a := by
    decide
  unfold Shelter.Any.Record.pin
  rcases two_kept s x z hx hz d with ⟨p,q⟩|⟨p,q⟩|⟨p,q⟩
  · rw [p,q,l,m,r,(maj b _).1,(maj b b).1]
  · rw [p,q,l,m,r,(maj b _).2.1,(maj b b).1]
  rw [p,q,l,m,r,(maj b _).2.2,(maj b b).1]

/-- **Three undamaged passes read one input.** -/
theorem all_equal {x : Record e 0} {y : Record e 1} {z : Record e 2}
    (hx : fitsSix e s 0 x) (hy : fitsSix e s 1 y) (hz : fitsSix e s 2 z)
    (dry : ∀ r, ¬risk e (s.ca r) (s.cb r)) :
    y.vote.arg = x.vote.arg ∧ z.vote.arg = x.vote.arg := by
  by_cases hit : risk e (s.ca 0) (s.cb 2)
  · have last : z.vote.arg = x.vote.arg :=
      first_arg hx hz (pin_of_equal (equal_of_calm s (calm_before s (dry 0) hit)) hx hz)
    refine ⟨?_,last⟩
    rcases where_struck s with calm|calm|mid
    · exact calm_arg hx hy (by decide) calm
    · exact (calm_arg hy hz (by decide) calm).symm.trans last
    exact (dry 1 mid).elim
  have first : ¬risk e (s.ca 0) (s.cb 1) := fun h => hit (risk_sub le_rfl
    ((step_before s (by decide : (1:Fin 3) < 2)).le.trans (s.compute 2).order.le) h)
  exact ⟨calm_arg hx hy (by decide) first,calm_arg hx hz (by decide) hit⟩

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any.all_equal
