module

public import Wait.Peak

/-! CLAUDE_1, 23 December 2026. §§17.5, 19.12. A whole row in Growing, after the vote and not beside a strike. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 4400
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {q : j.RecoveryWindow}
  {a b t snap : Time} {i m n : ℕ}

/-- A whole row late in the period, after the reading and not beside the strike. -/
theorem late_row {hits : Time → Prop} (near : ∀ c d, hits c → hits d → c < d+15*j.s.high)
    (all : ∀ c, q.u < c → c ≤ q.v+3*j.s.high → smudge j.s j.L j.h q.y q.a c → hits c)
    (h : Six.Schedule q) (seen : Deposit.Charge.Any.Reading h snap) :
    ∃ M : ℕ, snap ≤ (M:Time) ∧ (M:Time) < h.summit ∧ members j.r j.h q.y M ∧
      j.s.growing+j.s.Q ≤ (stateRow j.r j.h q.y M (j.s.Q/2)).age.val ∧
      q.u+800000000000000000000000000*((j.s.Q:Time)*j.s.high) ≤ (M:Time) ∧
      ∀ c, hits c →
        c+30000000000*j.s.high ≤ (M:Time) ∨ (M:Time)+30*j.s.high ≤ c := by
  have z := h.above
  have size := z.core.size
  have room : 400000000 ≤ j.s.plan.R :=
    (show 400000000 ≤ 2*SelfOrg.cost by decide).trans (Assembly.receiver.large g)
  have unit := (show (1:Time) ≤ j.s.high from Duet.FirstInk.Impact.oneHigh j)
  have pos := (show 0 < j.s.high from lt_of_lt_of_le (by norm_num) unit)
  have grow : j.s.growing + 13*j.s.Q = j.s.U := by unfold Level.U Level.stop; omega
  have huge := Cradle.Glass.Thrust.big_compute j
  have order : j.s.compute ≤ j.s.growing := by have := stages j.s; omega
  have on : h.pivot < j.s.Q := Nat.lt_of_succ_lt z.core.inner.2
  obtain ⟨_,_,high⟩ := Six.priced j.s 2 room size
  change Six.untilEnd j.s 2 + 2*j.s.Q + 100*j.s.Q ≤ j.s.growing at high
  obtain ⟨m,land⟩ := seen.moment
  have low := (seen.age h.pivot on).2
  rw [land.age] at low
  obtain ⟨x,gx⟩ := passHigh (n:=j.s.growing+3*j.s.Q) z room (by omega) (by omega)
  obtain ⟨y,gy⟩ := passHigh (n:=j.s.growing+6*j.s.Q) z room (by omega) (by omega)
  have xy := gx.ordered gy (by omega)
  have safe {a b : Time} (ua : q.u ≤ a) (bt : b ≤ h.summit) :
      ∀ s ∈ Set.Icc a b, (j.A.F (j.h (point j q.y h.pivot) s)).age.val < j.s.U-1 :=
    fun s l => (z.measured s ⟨ua.trans l.1,l.2.trans bt⟩).2.1
  have wide : x+(j.s.Q:Time)*j.s.high < y := by
    by_contra! close
    have drift := j.body_drift (z.life.during gx.lo.le xy.le gy.hi.le) close (safe gx.lo.le gy.hi.le)
    change heightAt j q.y h.pivot y ≤ heightAt j q.y h.pivot x+2*j.s.Q+2 at drift
    rw [gx.age,gy.age] at drift
    omega
  let danger := fun a : Time => ∃ c, hits c ∧
    a < c+30000000001*j.s.high ∧ c < a+30*j.s.high
  obtain ⟨a,n,ga,late,free⟩ : ∃ a n, Gate q h.pivot h.summit n a ∧ j.s.growing+3*j.s.Q ≤ n ∧ ¬danger a := by
    by_cases bad : danger x
    · refine ⟨y,_,gy,by omega,?_⟩
      rintro ⟨c,hc,lo,_⟩
      obtain ⟨d,hd,_,hi⟩ := bad
      have near := near c d hc hd
      have big : 100000000000*j.s.high ≤ (j.s.Q:Time)*j.s.high :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast size) zero_le
      rify at wide lo hi big pos near
      linarith only [wide,lo,hi,big,pos,near]
    exact ⟨x,_,gx,le_rfl,bad⟩
  have after := land.distant z ga (by omega)
  have Ma : ((⌊a⌋₊:ℕ):Time) ≤ a := Nat.floor_le zero_le
  have aM : a ≤ ((⌊a⌋₊:ℕ):Time)+j.s.high := (Nat.lt_floor_add_one a).le.trans (add_le_add le_rfl unit)
  have long : q.u+((800000000000000000000000000*j.s.Q+1:ℕ):Time)*j.s.high < a := by
    by_contra! close
    have drift := j.body_drift (z.life.during le_rfl ga.lo.le ga.hi.le) close (safe le_rfl ga.hi.le)
    change heightAt j q.y h.pivot a ≤ heightAt j q.y h.pivot q.u+2*_+2 at drift
    have := z.start
    rw [ga.age] at drift
    omega
  have long' : q.u+800000000000000000000000000*((j.s.Q:Time)*j.s.high)+j.s.high < a := by
    refine lt_of_le_of_lt (le_of_eq ?_) long
    push_cast
    ring
  have uM : q.u+800000000000000000000000000*((j.s.Q:Time)*j.s.high) ≤ ((⌊a⌋₊:ℕ):Time) := by
    rify at long' aM ⊢; linarith only [long',aM]
  have uM' := le_self_add.trans uM
  have Mt := Ma.trans_lt ga.hi
  have row : members j.r j.h q.y (⌊a⌋₊:ℕ) := by
    by_contra wrong
    obtain ⟨c,hit,up,lo⟩ := (z.measured _ ⟨uM',Mt.le⟩).2.2 wrong
    refine free ⟨c,all c hit.1 (up.trans (add_le_add_left (Mt.le.trans z.date.2) _)) hit.2,?_,?_⟩
    · rify at aM lo pos ⊢; linarith only [aM,lo,pos]
    · rify at Ma up pos ⊢; linarith only [Ma,up,pos]
  have drift := j.body_drift (n:=1) (z.life.during uM' Ma ga.hi.le) (by
    rw [Nat.cast_one,one_mul]; exact aM) (safe uM' ga.hi.le)
  change heightAt j q.y h.pivot a ≤ heightAt j q.y h.pivot (⌊a⌋₊:ℕ)+2*1+2 at drift
  rw [ga.age] at drift
  have gap : heightAt j q.y h.pivot (⌊a⌋₊:ℕ) ≤ (stateRow j.r j.h q.y (⌊a⌋₊:ℕ) (j.s.Q/2)).age.val+j.s.Q :=
    pitch_distance (s:=j.s) (n:=j.s.Q) row.2.1 (by omega) h.pivot on (by omega) (by omega)
  refine ⟨⌊a⌋₊,?_,Mt,row,by omega,uM,fun c hc => ?_⟩
  · rify at after aM pos ⊢; linarith only [after,aM,pos]
  by_contra! no
  refine free ⟨c,hc,?_,?_⟩
  · have := no.1; rify at this aM pos ⊢; linarith only [this,aM,pos]
  · have := no.2; rify at this Ma pos ⊢; linarith only [this,Ma,pos]

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.late_row
