module

public import Gacs.Paper.Frontier.ShelterGate
public import Gacs.Paper.Frontier.CurtainMask
public import Gacs.Paper.Frontier.CurtainStand
public import Finish.Sweep

/-! CLAUDE_1, 23 December 2026. §§17.2, 19.7, 20.2. Every column that lives keeps the clock of the row up to the
summit: at most sixty-one million dwells earlier the row was whole, and in that time a clock moves little. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
variable {D : Design} {δ : ℝ} {j : Stage D δ} {e : j.RecoveryWindow}
    {i k n : ℕ} {t σ s a b w : Time}

/-- At most sixty-one million dwells before any date up to the summit the row was whole. -/
theorem Ascent.base_row (z : Ascent e i σ) (first : members j.r j.h e.y e.u) (date : t ∈ Set.Icc e.u σ) :
    ∃ s, e.u ≤ s ∧ s ≤ t ∧ t ≤ s+((61000000:ℕ):Time)*j.s.high ∧ members j.r j.h e.y s := by
  have pos : 0 ≤ (j.s.high:ℝ) := NNReal.coe_nonneg _
  by_cases row : members j.r j.h e.y t
  · exact ⟨t,date.1,le_rfl,le_self_add,row⟩
  obtain ⟨v,hit,vt,tv⟩ := (z.measured t date).2.2 row
  by_cases near : v ≤ e.u+40*j.s.high
  · refine ⟨e.u,le_rfl,date.1,?_,first⟩
    rify at tv near ⊢; linarith only [tv,near,pos]
  obtain ⟨s,eq⟩ := exists_add_of_le (le_add_self.trans (not_le.mp near).le : 40*j.s.high ≤ v)
  rw [add_comm] at eq
  have us : e.u ≤ s := by
    have := (not_le.mp near).le
    rw [eq] at this
    exact le_of_add_le_add_right this
  have st : s ≤ t := by rify at vt eq ⊢; linarith only [vt,eq,pos]
  refine ⟨s,us,st,by rify at tv eq ⊢; linarith only [tv,eq,pos],?_⟩
  by_contra no
  obtain ⟨v',hit',vs,_⟩ := (z.measured s ⟨us,st.trans date.2⟩).2.2 no
  have close := (e.close_by hit' hit.2).2
  rify at vs close eq
  linarith only [vs,close,eq,pos]

/-- **Two columns that live from a whole row keep their distance**, for sixty-one million dwells. -/
theorem pair_near (row : members j.r j.h e.y s) (short : t ≤ s+((61000000:ℕ):Time)*j.s.high)
    (ri : MemberRun j.A (point j e.y i) s t) (rk : MemberRun j.A (point j e.y k) s t)
    (oi : i < j.s.Q) (ok : k < j.s.Q) (left : i ≤ k+n) (right : k ≤ i+n)
    (lo : 1000000000+n ≤ heightAt j e.y i s) (hi : heightAt j e.y i s+1000000000+n ≤ j.s.U) :
    heightAt j e.y k t ≤ heightAt j e.y i t+n+250000000 ∧
      heightAt j e.y i t ≤ heightAt j e.y k t+n+250000000 := by
  have up : heightAt j e.y k s ≤ heightAt j e.y i s+n := pitch_distance (n:=n) row.2.1 oi k ok left right
  have down : heightAt j e.y i s ≤ heightAt j e.y k s+n := pitch_distance (n:=n) row.2.1 ok i oi right left
  have di := j.stored_drift ri short (A:=heightAt j e.y i s) (B:=heightAt j e.y i t) rfl rfl
  have dk := j.stored_drift rk short (A:=heightAt j e.y k s) (B:=heightAt j e.y k t) rfl rfl
  have li : heightAt j e.y i t < j.s.U := (stateRow j.r j.h e.y t i).age.isLt
  have lk : heightAt j e.y k t < j.s.U := (stateRow j.r j.h e.y t k).age.isLt
  omega

/-- The same column at the two dates. -/
theorem self_near (short : t ≤ s+((61000000:ℕ):Time)*j.s.high) (rk : MemberRun j.A (point j e.y k) s t)
    (lo : 1000000000 ≤ heightAt j e.y k s) (hi : heightAt j e.y k s+1000000000 ≤ j.s.U) :
    heightAt j e.y k t ≤ heightAt j e.y k s+125000000 ∧
      heightAt j e.y k s ≤ heightAt j e.y k t+125000000 := by
  have dk := j.stored_drift rk short (A:=heightAt j e.y k s) (B:=heightAt j e.y k t) rfl rfl
  have lk : heightAt j e.y k t < j.s.U := (stateRow j.r j.h e.y t k).age.isLt
  omega

/-- Below the summit the whole row is at most Q above the reserve line. -/
theorem Ascent.top (z : Ascent e i σ) (row : members j.r j.h e.y s) (us : e.u ≤ s) (sσ : s < σ)
    (ok : k < j.s.Q) : heightAt j e.y k s+5*j.s.Q < j.s.U := by
  have y := z.young s ⟨us,sσ⟩
  have oi : i < j.s.Q := Nat.lt_of_succ_lt z.core.inner.2
  have up : heightAt j e.y k s ≤ heightAt j e.y i s+j.s.Q :=
    pitch_distance (n:=j.s.Q) row.2.1 oi k ok (by omega) (by omega)
  change heightAt j e.y i s+6*j.s.Q < j.s.U at y
  omega

/-- Two blocks of columns apart, the tests on a block see no strike. -/
theorem open_columns {R : ℕ} (scale : Parity.Height.Scale j.s.plan R) (room : Lift21.wideEnough ≤ j.s.plan.R)
    (used : 11*((Parity.Height.checks j.s+8)*(54*j.s.P)) ≤ 2*j.s.Q)
    (e : j.RecoveryWindow) :
    ∃ i, Stage.inside j.s i Curtain.radius ∧ j.cleanStrip e.y i Curtain.radius e.u e.v ∧ 11*i ≤ 2*j.s.Q := by
  let W := 54*j.s.P
  have sz : 2*Curtain.radius+60 ≤ W := Curtain.size scale room
  have pos : 0 < W := by omega
  obtain ⟨z,all⟩ := Curtain.cover e
  -- one of the blocks 2 and 4 misses the strike
  have pick : ∃ p, 2 ≤ p ∧ p ≤ 4 ∧ (W*p+Curtain.radius+60 ≤ z ∨ z+Curtain.radius+60 ≤ W*p) := by
    by_cases low : z+Curtain.radius+60 ≤ W*4
    · exact ⟨4,by omega,le_rfl,.inr low⟩
    exact ⟨2,le_rfl,by omega,.inl (by omega)⟩
  obtain ⟨p,p2,p4,far⟩ := pick
  have low := Nat.mul_le_mul_left W p2
  have high := Nat.mul_le_mul_right W (show p+1 ≤ Parity.Height.checks j.s+8 by omega)
  rw [Nat.mul_two] at low
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm p] at high
  change 11*((Parity.Height.checks j.s+8)*W) ≤ 2*j.s.Q at used
  have mid : Stage.inside j.s (W*p) Curtain.radius := by unfold Stage.inside; omega
  refine ⟨W*p,mid,?_,by omega⟩
  intro k near t date
  by_contra no
  unfold Stage.inside at mid
  unfold Stage.around at near
  have := all k ⟨by omega,t,date,no⟩
  omega

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Ascent.base_row
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.pair_near
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Ascent.top
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.open_columns
