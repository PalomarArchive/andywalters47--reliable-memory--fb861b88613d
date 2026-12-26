module

public import Ports.Stood
public import Ports.Refresh

/-! CLAUDE_1, 24 December 2026. §§16.4, 19.5, 21.4. **The two rows beside a sample.** On ground without strikes a row which is whole up to a sample and
ready in it is one strip up to its end. Its ages rise by a bounded number in a bounded time. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon
open Stage Stage.Pending
open Damage
open WorkBand.Cycle
open WorkBand (heightAt)
open Gacs.Paper.Uniform.Live (margin)
variable {g : Goal} {j : MachineStage g} {o x : ℤ} {a b d s t w L H T : Time} {i k n C : ℕ}

/-- A whole row before its cut, on a band without strikes, is a strip. -/
theorem body_of_rows (dry : j.clearBand o d H) (da : d+j.s.high ≤ s) (sH : s ≤ H) (rows : ∀ t ∈ Set.Icc s H, members j.r j.h o t)
    (low : ∀ t ∈ Set.Ico s H, j.belowAt o (j.s.Q/2) t) : j.BodyStrip o s H (j.s.Q/2) := by
  have fund : funded j.s := affordable ((by decide : 400000000 ≤ Lift21.wideEnough).trans (Assembly.receiver.room g))
  have q := (stages j.s).1
  exact j.body_warm_gate fund dry da sH ⟨by omega,by omega,fun v dv _ => rows v dv,low⟩

/-- A ready row is before its cut. -/
theorem Ready.low (r : Ready j o t) : j.belowAt o (j.s.Q/2) t := by
  have q := (stages j.s).1
  obtain ⟨_,_,s3,_⟩ := shares j
  have := r.2 _ (show j.s.Q/2 < j.s.Q by omega)
  simp only [Uniform.Live.safe,decide_eq_true_eq] at this
  have := this.2
  unfold belowAt
  omega

/-- **The strip before the sample goes on through it.** -/
theorem prolong (body : j.BodyStrip o s L (j.s.Q/2)) (dry : j.clearBand o d H) (da : d+j.s.high ≤ s) (sL : s ≤ L) (LH : L ≤ H)
    (ready : ∀ t ∈ Set.Icc L H, Ready j o t) : j.BodyStrip o s H (j.s.Q/2) := by
  refine body_of_rows dry da (sL.trans LH) (fun t ht => ?_) fun t ht => ?_
  · rcases le_total t L with h|h
    · exact body.rows t ⟨ht.1,h⟩
    exact (ready t ⟨h,ht.2⟩).1
  rcases lt_or_ge t L with h|h
  · exact body.low t ⟨ht.1,h⟩
  exact (ready t ⟨h,ht.2.le⟩).low

/-- **In C passages of one read the ages rise by at most C row lengths** and little more than one percent of it. -/
theorem slow_ages (body : j.BodyStrip o a b i) (on : n < j.s.Q) (late : EarlyStrip.margin j a ≤ w) (wt : w ≤ t) (tb : t ≤ b)
    (len : t ≤ w+(C:Time)*halfRead j.s) : 264*heightAt j o n t ≤ 264*heightAt j o n w+800+3*(C*j.s.Q) := by
  obtain ⟨K,rise,time⟩ := body.climbs on late wt tb
  have ratio : 2*j.s.high ≤ 3*j.s.low := (limits j.s).2.2.2.2
  have pos : 0 < j.s.low := (limits j.s).2.2.1
  have : 2*K ≤ 3*(C*j.s.Q) := by
    have s1 : ((2*K:ℕ):Time)*j.s.low ≤ ((3*(C*j.s.Q):ℕ):Time)*j.s.low := by
      have r := mul_le_mul_of_nonneg_left ratio (zero_le (a:=(C:Time)*j.s.Q))
      unfold halfRead at len
      push_cast
      rify at time len r ⊢
      linarith only [time,len,r]
    exact_mod_cast le_of_mul_le_mul_right s1 pos
  change 132*heightAt j o n t ≤ 132*heightAt j o n w+400+K at rise
  omega

theorem rising (body : j.BodyStrip o a b i) (on : n < j.s.Q) (late : EarlyStrip.margin j a ≤ w) (wt : w ≤ t) (tb : t ≤ b) :
    heightAt j o n w ≤ heightAt j o n t := body.monotone on late wt tb

/-- The ages of a whole row lie within one row length. -/
theorem even_row (row : members j.r j.h o t) (on : n < j.s.Q) (ok : k < j.s.Q) : heightAt j o n t ≤ heightAt j o k t+j.s.Q :=
  pitch_distance (n:=j.s.Q) row.2.1 ok _ on (by omega) (by omega)

/-- **A bounded number of ages takes a bounded time.** -/
theorem brief_ages (body : j.BodyStrip o a b i) (on : n < j.s.Q) (late : EarlyStrip.margin j a ≤ w) (_wt : w ≤ t) (tb : t ≤ b)
    (young : heightAt j o n w ≤ Gap15.stopAt j.s) (few : heightAt j o n t ≤ heightAt j o n w+5000*j.s.Q) : t ≤ w+1000000*halfRead j.s := by
  have H : 0 < j.s.high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  rcases le_total t (w+2000*(j.s.Q:Time)*j.s.high) with h|h
  · refine h.trans (add_le_add_right ?_ w)
    unfold halfRead
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
  have price := body.risen on late young h tb
  change _+((132*(j.s.U-heightAt j o n t):ℕ):Time)*_ ≤ _+((132*(j.s.U-heightAt j o n w):ℕ):Time)*_ at price
  have nat : 132*(j.s.U-heightAt j o n w) ≤ 132*(j.s.U-heightAt j o n t)+660000*j.s.Q := by omega
  have cast : ((132*(j.s.U-heightAt j o n w):ℕ):Time)*j.s.high ≤ ((132*(j.s.U-heightAt j o n t)+660000*j.s.Q:ℕ):Time)*j.s.high :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast nat) H.le
  generalize 132*(j.s.U-heightAt j o n t) = u at *
  generalize 132*(j.s.U-heightAt j o n w) = v at *
  unfold halfRead
  push_cast at cast
  have q : (0:ℝ) ≤ (j.s.Q:ℝ)*j.s.high := mul_nonneg (Nat.cast_nonneg _) (NNReal.coe_nonneg _)
  rify at price cast ⊢
  linarith only [price,cast,q]

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.prolong
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.slow_ages
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.brief_ages
