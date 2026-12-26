module

public import Gacs.Paper.Frontier.ShelterGate

/-! Each of the three evaluations has actual opening and closing
dates. The entire recovery allowance plus both guard margins fits
between successive bands. This uses the funded level, not a toy
period or a limit on the number of recovery attempts. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
variable {D : Design} {δ : ℝ} {j : Stage D δ} (e : j.RecoveryWindow)
    {r k : Fin 3} {i : ℕ} {t v a b : Time}

variable {e}

theorem roundRange (s : Level) (r : Fin 3) (room : 400000000 ≤ s.plan.R) :
    s.compute ≤ beginRound s r ∧ beginRound s r < endRound s r ∧
    endRound s r ≤ s.process + 2*s.Q := by
  have early : s.compute ≤ Wave.origin s r := le_self_add
  have limit := (Wave.room s r).1
  have size := (interval s r room).2.2.2
  unfold beginRound endRound Eval.unit
  unfold Eval.unit at size
  omega

theorem gap (s : Level) (size : 100000000000 ≤ s.Q) (room : 400000000 ≤ s.plan.R)
    (h : r < k) : endRound s r + 124000002 < beginRound s k := by
  have spaced := Nat.mul_le_mul_right (Eval.span s)
    (show r.val+1 ≤ k.val from h)
  rw [Nat.add_mul,one_mul] at spaced
  have wide := (interval s r room).2.2.2
  unfold endRound beginRound Wave.origin Eval.unit
  unfold Eval.unit at wide
  omega

structure Band (e : j.RecoveryWindow) (i : ℕ) (t : Time) (r : Fin 3) (a b : Time) : Prop where
  left : Gate e i t (beginRound j.s r) a
  right : Gate e i t (endRound j.s r) b
  order : a < b

theorem Ascent.bands (z : Ascent e i t) (room : 400000000 ≤ j.s.plan.R) (r : Fin 3) :
    ∃ a b, Band e i t r a b := by
  obtain ⟨low,inc,high⟩ := roundRange j.s r room
  have later : j.s.process + 2*j.s.Q ≤ j.s.growing := by
    have pos := (Eleven.lengths j.s.plan (j.s.n+1)).2.2.1
    have paid : 2 ≤ j.s.plan.R * j.s.next.P := le_trans (by omega : 2 ≤ j.s.plan.R) (Nat.le_mul_of_pos_right _ pos)
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ paid) _
  replace high := high.trans later
  obtain ⟨a,al⟩ := z.pass room low (inc.le.trans high)
  obtain ⟨b,bh⟩ := z.pass room (low.trans inc.le) high
  exact ⟨a,b,al,bh,al.ordered bh inc⟩

def risk (e : j.RecoveryWindow) (a b : Time) : Prop :=
  ∃ w, smudge j.s j.L j.h e.y e.a w ∧ w ≤ b+3*j.s.high ∧ a ≤ w+60000000*j.s.high

theorem single (z : Ascent e i t) (room : 400000000 ≤ j.s.plan.R)
    {c d : Time} (one : Band e i t r a b) (two : Band e i t k c d)
    (h : r < k) (x : risk e a b) (y : risk e c d) : False := by
  obtain ⟨u,h₁,p,_⟩ := x
  obtain ⟨v,h₂,_,q⟩ := y
  have spread := Gate.distant z one.right two.left (gap j.s z.core.size room h)
  have near := (abs_lt.mp (Twenty.brief j.r j.h e.guarded h₂ h₁)).2
  rw [← NNReal.coe_lt_coe] at spread
  rw [← NNReal.coe_le_coe] at p q
  push_cast at spread p q
  linarith only [near,spread,p,q,NNReal.coe_nonneg j.s.high]

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

