module

public import Wait.Opens
public import Wait.Turn
public import Wait.Lately
public import Wait.Mask
public import Wait.Column
public import Wait.Quit
public import Wait.QuitPath
public import Wait.QuitWide
public import Wait.After
public import Finish.Stay
public import Finish.Near
public import Wait.Joined
public import Wait.Past

/-! CLAUDE_1, 23 December 2026. §§17.5, 19.12, 20.2. The row decides once. Up to one half read after the last
candidate no living column reaches a second decision: the columns away from the strike are idle from Growing to
that candidate, and a whole row holds all clocks together. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Deposit
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Parity.Height
open Stage Stage.Ballot Stage.Pending Shelter
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4500
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Caller.Field Live.Access Template
open WorkBand.Cycle.Deposit.Charge
open Cradle Cradle.Glass Cradle.Glass.Thrust
open Splice Gap15 Seventeen.Locus Ribbon RS
open WorkBand.Cycle.Shelter.Duet WorkBand.Cycle.Shelter.Duet.FirstInk
open Ridge Ridge.Barrier Damage Stage.Doom Spine Spine.Passage.Chain
open Cradle.Glass.Onset (fullHeat bulk)
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task} {k : ℕ} {w z : Time}

/-- At the summit every living column is at most eight colony lengths before the turnover. -/
theorem summit_age (s : Six.Schedule (completed e).window) (first : members j.r j.h e.x e.u) (on : k < j.s.Q)
    (life : MemberRun j.A (point j e.x k) e.u s.summit) :
    j.s.U ≤ heightAt j e.x k s.summit+8*j.s.Q := by
  have up := s.above
  have size := up.core.size
  have pivot : s.pivot < j.s.Q := Nat.lt_of_succ_lt up.core.inner.2
  obtain ⟨c,uc,cs,short,row⟩ := up.base_row first (t:=s.summit) ⟨up.date.1,le_rfl⟩
  have late := up.summit
  change ¬heightAt j e.x s.pivot s.summit+6*j.s.Q < j.s.U at late
  have near : heightAt j e.x s.pivot c ≤ heightAt j e.x k c+j.s.Q :=
    pitch_distance (s:=j.s) (n:=j.s.Q) row.2.1 on _ pivot (by omega) (by omega)
  rcases cs.eq_or_lt with eq|lt
  · rw [eq] at near
    omega
  have dp := j.body_drift (up.life.during uc cs le_rfl) short
    (fun t h => (up.measured t ⟨uc.trans h.1,h.2⟩).2.1)
  change heightAt j e.x s.pivot s.summit ≤ heightAt j e.x s.pivot c+2*61000000+2 at dp
  have dk := j.stored_drift (life.during uc cs le_rfl) short (A:=heightAt j e.x k c)
    (B:=heightAt j e.x k s.summit) rfl rfl
  have top : heightAt j e.x k c+5*j.s.Q < j.s.U := up.top row uc lt on
  omega

/-- After the summit no living column is again between Compute and Growing, up to one half read after the
last candidate. -/
theorem no_return (init : j.startBirth) (hit : e.oneIsland) (s : Six.Schedule (completed e).window)
    (H : Thrust.Between j e.x e.a z e.u z) (zv : z ≤ e.v) (first : members j.r j.h e.x e.u) (on : k < j.s.Q)
    (life : MemberRun j.A (point j e.x k) e.u w)
    (lo : j.s.compute+9*j.s.Q ≤ heightAt j e.x k w) (hi : heightAt j e.x k w+9*j.s.Q ≤ j.s.growing)
    (near : w ≤ z+halfRead j.s) : w < s.summit := by
  by_contra! beyond
  have room := size_ok g j
  have up := s.above
  have size := up.core.size
  have pos : (0:ℝ) ≤ j.s.high := NNReal.coe_nonneg _
  have big := compute j.s room
  have order := (WorkBand.interval j.s 0 room)
  have far : j.s.process+400000000*j.s.Q ≤ j.s.growing := by
    have p := (Eleven.lengths j.s.plan (j.s.n+1)).2.2.1
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (room.trans (Nat.le_mul_of_pos_right _ p))) _
  have grow : j.s.growing + 13*j.s.Q = j.s.U := by unfold Level.U Level.stop; omega
  have high := summit_age s first on (life.during le_rfl up.date.1 beyond)
  have top : heightAt j e.x k s.summit < j.s.U := (stateRow j.r j.h e.x s.summit k).age.isLt
  have half : halfRead j.s = (j.s.Q:Time)*j.s.high := rfl
  -- the second decision is far after the summit
  have gap : s.summit+4*halfRead j.s < w := by
    by_contra! close
    have dk := j.stored_drift (n:=4*j.s.Q) (life.during up.date.1 beyond le_rfl) (by
      refine close.trans (le_of_eq ?_)
      rw [half]; push_cast; ring) (A:=heightAt j e.x k s.summit) (B:=heightAt j e.x k w) rfl rfl
    omega
  -- a whole row in Growing, not beside the strike
  have band := wide_band e hit
  let hits := fun c => ∃ X, j.strike e.x (leadIn j.s e.u) e.v X c
  obtain ⟨snap,seen⟩ := Charge.Any.reading s
  obtain ⟨M,sM,Ms,row,late,long',apart⟩ := late_row (hits:=hits)
    (fun c d ⟨_,x⟩ ⟨_,y⟩ => (j.near_hit band x y).2.2) (by
      rintro c uc cv ⟨X,on,_,bad⟩
      refine ⟨X,?_,(tsub_le_self.trans_lt uc).trans_le le_self_add,cv,bad⟩
      change _ ≤ X ∧ X < _ at on
      unfold Ten.lo Ten.hi Ten.pad at on
      simp only [Bool.false_eq_true,ite_false] at on
      unfold Stage.reach
      change e.x-0-(j.s.next.B:ℤ)/10 ≤ X ∧ X < e.x+(j.s.next.B:ℤ)+0+((j.s.next.B:ℤ)+9)/10 at on
      omega) s seen
  have long : e.u+8*Thrust.length j.s ≤ (M:Time) := by
    refine le_trans (add_le_add_right ?_ _) long'
    unfold Cradle.Glass.Thrust.length halfRead
    rw [←mul_assoc (8:Time)]
    exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
  have Mz : (M:Time) ≤ z := by
    have := Ms.le
    rify at this gap near ⊢
    linarith only [this,gap,near,NNReal.coe_nonneg (halfRead j.s)]
  have uM : e.u ≤ (M:Time) := le_self_add.trans long
  -- a column away from the strike
  obtain ⟨scar,away⟩ := mask (q:=cutAt e zv) H rfl rfl rfl
  obtain ⟨p,out,small⟩ : ∃ p, Twenty.outside scar p ∧ p < checks j.s+8 := by
    by_contra! none
    have cover (p : ℕ) (h : p < 5) : ∃ n, scar n ≤ p ∧ p < scar n+2 := by
      by_contra! no
      exact (none p fun n h => (no n h.1).not_gt h.2).not_gt (by omega)
    have c₀ := cover 0 (by omega)
    have c₁ := cover 1 (by omega)
    have c₂ := cover 2 (by omega)
    have c₃ := cover 3 (by omega)
    have c₄ := cover 4 (by omega)
    simp only [Fin.exists_fin_two] at c₀ c₁ c₂ c₃ c₄
    omega
  have wide : 0 < 54*j.s.P := by
    have := (Eleven.lengths j.s.plan j.s.n).2.2.1
    change 0 < j.s.P at this
    omega
  have A := away p out small 0 wide
  have oi : 54*j.s.P*p+0 < j.s.Q := by have := A.hi; omega
  have keep := (column init H A row Mz late long (fun X c st => apart c ⟨X,st.1,st.2.1,
    st.2.2.1.trans (add_le_add_left zv _),st.2.2.2⟩)).1
  -- a whole row just before the second decision
  obtain ⟨E,Et,tE,rowE⟩ := linked_row H.link (t:=min w z)
    (le_min life.first (uM.trans Mz)) (min_le_right _ _)
  have wt : w ≤ min w z+halfRead j.s := by
    rcases le_total w z with h|h
    · rw [min_eq_left h]; exact le_self_add
    rw [min_eq_right h]; exact near
  have Ew := Et.trans (min_le_left w z)
  have Ez := Et.trans (min_le_right w z)
  have ME : (M:Time) ≤ E := by
    have := Ms.le
    rify at this gap wt tE ⊢
    linarith only [this,gap,wt,tE,NNReal.coe_nonneg (halfRead j.s)]
  have dk := j.stored_drift (n:=3*j.s.Q) (life.during (uM.trans ME) Ew le_rfl) (by
    have eq : ((3*j.s.Q:ℕ):Time)*j.s.high = 3*halfRead j.s := by rw [half]; push_cast; ring
    rw [eq]
    rify at wt tE ⊢
    linarith only [wt,tE]) (A:=heightAt j e.x k E) (B:=heightAt j e.x k w) rfl rfl
  have kE : heightAt j e.x k E < j.s.U := (stateRow j.r j.h e.x E k).age.isLt
  have warm : fullHeat j e.x E := fun i ink => ⟨Sprout.stamped rowE (bulk ink).site,by
    have near := cohort_near (n:=j.s.Q) rowE (bulk ink).site on (by have := (bulk ink).site; omega) (by omega)
    change min (heightAt j e.x k E) (j.s.U-heightAt j e.x k E) ≤ Phase.phase j (pitch j e.x i) E+j.s.Q at near
    omega⟩
  have mem := one_period rowE warm
  have one : heightAt j e.x k E ≤ heightAt j e.x (54*j.s.P*p+0) E+j.s.Q :=
    pitch_distance (s:=j.s) (n:=j.s.Q) mem.2.1 oi k on (by omega) (by omega)
  have two : heightAt j e.x (54*j.s.P*p+0) E ≤ heightAt j e.x k E+j.s.Q :=
    pitch_distance (s:=j.s) (n:=j.s.Q) mem.2.1 on _ oi (by omega) (by omega)
  have idle := keep.off E ⟨ME,Ez⟩
  change heightAt j e.x (54*j.s.P*p+0) E < j.s.compute ∨ j.s.growing ≤ heightAt j e.x (54*j.s.P*p+0) E at idle
  omega

/-- **No second decision** up to one half read after the last candidate. -/
theorem one_decision (init : j.startBirth) (hit : e.oneIsland) (s : Six.Schedule (completed e).window)
    (H : Thrust.Between j e.x e.a z e.u z) (zv : z ≤ e.v) (first : members j.r j.h e.x e.u) (on : k < j.s.Q)
    (life : MemberRun j.A (point j e.x k) e.u w) (now : heightAt j e.x k w = j.s.process)
    (near : w ≤ z+halfRead j.s) : w < s.summit := by
  have order := WorkBand.interval j.s 0 (size_ok g j)
  have far : j.s.process+400000000*j.s.Q ≤ j.s.growing := by
    have p := (Eleven.lengths j.s.plan (j.s.n+1)).2.2.1
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ((size_ok g j).trans (Nat.le_mul_of_pos_right _ p))) _
  refine no_return init hit s H zv first on life ?_ ?_ near
  · rw [now]; omega
  rw [now]; omega

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Deposit
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.one_decision
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.no_return
