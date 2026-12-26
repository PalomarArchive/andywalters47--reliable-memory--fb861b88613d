module

public import Ports.Settle
public import Survey23.Choose
public import Survey23.OneWing
public import Wait.Past

/-! CLAUDE_1, 24 December 2026. §§17.5, 19.5. A row which is warm after a strike and kept its cells had been there, whole,
shortly before the strike, and at about the same phase. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open Stage.RecoveryWindow Stage.Doom Spread Impact

open Ridge Ridge.Barrier Damage
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b c d h l p q r s t u v w A E T : Time} {y z : ℤ} {i k m n N : ℕ}


theorem gap_sites (near : |pitch j o n-pitch j o i| ≤ m*(j.s.B:ℤ)) : i ≤ n+m ∧ n ≤ i+m := by
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have eq : pitch j o n-pitch j o i = ((n:ℤ)-i)*j.s.B := by
    simp only [pitch,Nineteen.place]; ring
  rw [eq,abs_mul,abs_of_pos pos] at near
  have := abs_le.mp (le_of_mul_le_mul_right near pos)
  omega

theorem sites_gap (l : i ≤ n+m) (r : n ≤ i+m) : |pitch j o n-pitch j o i| ≤ m*(j.s.B:ℤ) := by
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have eq : pitch j o n-pitch j o i = ((n:ℤ)-i)*j.s.B := by
    simp only [pitch,Nineteen.place]; ring
  rw [eq,abs_mul,abs_of_pos pos]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr (by omega)) pos.le

/-- On the same wing, a few thousand pitches away: an inner pitch which is not near z. -/
theorem same_wing (j : MachineStage g) (o z : ℤ) {D : Bool} (site : sector j.s o (pitch j o k) D) :
    ∃ i, Dusk.Bulk j.s i ∧ i ≤ k+5000 ∧ k ≤ i+5000 ∧ 460*(j.s.B:ℤ) ≤ |pitch j o i-z| ∧
      ∀ n, i ≤ n+129 → n ≤ i+129 → sector j.s o (pitch j o n) D := by
  have wide := Debit.broadWidth j
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  obtain ⟨on,side⟩ := (Reach.atSide j o D k).mp site
  unfold Twelve.center at side
  have one (m : ℕ) (h : 460*(j.s.B:ℤ) ≤ |pitch j o m-z| ∨ 460*(j.s.B:ℤ) ≤ |pitch j o (m+3000)-z|) :
      ∃ i, (i = m ∨ i = m+3000) ∧ 460*(j.s.B:ℤ) ≤ |pitch j o i-z| := by
    rcases h with h|h
    · exact ⟨m,.inl rfl,h⟩
    exact ⟨m+3000,.inr rfl,h⟩
  have pair (m : ℕ) := one m (by
    by_contra! both
    have eq : pitch j o (m+3000) = pitch j o m+3000*(j.s.B:ℤ) := by
      simp only [pitch,Nineteen.place]; push_cast; ring
    obtain ⟨h1,h2⟩ := both
    rw [eq] at h2
    rw [abs_lt] at h1 h2
    omega)
  have finish (i : ℕ) (ink : Dusk.Bulk j.s i) (same : if D then (i:ℤ)+1100 ≤ (j.s.Q:ℤ)/2 else (j.s.Q:ℤ)/2+1100 ≤ i)
      (n : ℕ) (l : i ≤ n+129) (r : n ≤ i+129) : sector j.s o (pitch j o n) D := by
    refine (Reach.atSide j o D n).mpr ⟨by unfold Dusk.Bulk at ink; omega,?_⟩
    unfold Twelve.center
    cases D <;> simp only [Bool.false_eq_true,ite_false,ite_true] at same ⊢ <;> omega
  by_cases low : k < j.s.Q/4 ∨ (j.s.Q/2 ≤ k ∧ k < 3*(j.s.Q/4))
  · obtain ⟨i,which,far⟩ := pair (k+2000)
    have ink : Dusk.Bulk j.s i := by
      unfold Dusk.Bulk
      cases D <;> simp only [Bool.false_eq_true,ite_false,ite_true] at side <;> omega
    exact ⟨i,ink,by omega,by omega,far,finish i ink (by
      cases D <;> simp only [Bool.false_eq_true,ite_false,ite_true] at side ⊢ <;> omega)⟩
  obtain ⟨i,which,far⟩ := pair (k-5000)
  have ink : Dusk.Bulk j.s i := by
    unfold Dusk.Bulk
    cases D <;> simp only [Bool.false_eq_true,ite_false,ite_true] at side <;> omega
  exact ⟨i,ink,by omega,by omega,far,finish i ink (by
    cases D <;> simp only [Bool.false_eq_true,ite_false,ite_true] at side ⊢ <;> omega)⟩

/-- One step back of at most ten billion dwells on columns away from z. -/
theorem hop (init : j.startBirth) (off : ∀ y t, j.strike o a E y t → |y-z| ≤ 15*(j.s.B:ℤ)) (on : i < j.s.Q)
    (far : 70*(j.s.B:ℤ) ≤ |pitch j o i-z|) (start : a+2*j.s.high ≤ u) (uv : u ≤ v) (stop : v ≤ E)
    (span : v ≤ u+10000000000*j.s.high) (here : belonging j.A o (pitch j o i) v)
    (large : 1000000000000 < Phase.phase j (pitch j o i) v) :
    ∃ n < j.s.Q, |pitch j o n-pitch j o i| ≤ 43*(j.s.B:ℤ) ∧ ∃ s ∈ Set.Icc u (u+4*j.s.high),
      belonging j.A o (pitch j o n) s ∧ Phase.phase j (pitch j o i) v ≤ Phase.phase j (pitch j o n) s+1000000000000 := by
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have calm (y : ℤ) (near : |y-pitch j o i| ≤ 43*(j.s.B:ℤ)) : Frontier.Quiet j.s j.L j.h y u v := by
    refine quiet_off off on (by omega) ?_ start stop
    have := abs_sub_le (pitch j o i) y z
    rw [abs_sub_comm (pitch j o i) y] at this
    omega
  have ready : 2*j.s.high ≤ u := le_add_self.trans start
  obtain ⟨y,near,s,date,mem,cost⟩ := Phase.back i
    ⟨init,span,fun y _ near t date => j.quiet_see (calm y near) ready date.1 date.2⟩
    (fun y h => j.quiet_column (calm y h.2) ready) here uv large
  obtain ⟨n,dest,rfl⟩ := Cradle.Splice.spot mem
  exact ⟨n,dest,near,s,date,mem,cost⟩

/-- Twenty four billion dwells back, over a strike at z. -/
theorem over (init : j.startBirth) (off : ∀ y t, j.strike o a E y t → |y-z| ≤ 15*(j.s.B:ℤ)) (on : i < j.s.Q)
    (far : 460*(j.s.B:ℤ) ≤ |pitch j o i-z|) (start : a+2*j.s.high ≤ c) (date : c+24300000000*j.s.high = v) (stop : v ≤ E)
    (here : belonging j.A o (pitch j o i) v) (large : 3000000000000 < Phase.phase j (pitch j o i) v) :
    ∃ n < j.s.Q, i ≤ n+129 ∧ n ≤ i+129 ∧ ∃ s ∈ Set.Icc c (c+4*j.s.high), belonging j.A o (pitch j o n) s := by
  have pos := Damage.positive j.s
  have one : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  obtain ⟨n1,on1,near1,s1,date1,mem1,cost1⟩ := hop (u:=c+16200000000*j.s.high) init off on (by omega)
    (by rify at start pos ⊢; linarith only [start,pos]) (by rify at date pos ⊢; linarith only [date,pos]) stop
    (by rify at date pos ⊢; linarith only [date,pos]) here (by omega)
  have low1 := date1.1
  have top1 := date1.2
  have far1 := abs_sub_le (pitch j o i) (pitch j o n1) z
  rw [abs_sub_comm (pitch j o i) (pitch j o n1)] at far1
  obtain ⟨n2,on2,near2,s2,date2,mem2,cost2⟩ := hop (u:=c+8100000000*j.s.high) init off on1 (by omega)
    (by rify at start pos ⊢; linarith only [start,pos]) (by rify at low1 pos ⊢; linarith only [low1,pos])
    (by rify at top1 stop date pos ⊢; linarith only [top1,stop,date,pos])
    (by rify at top1 pos ⊢; linarith only [top1,pos]) mem1 (by omega)
  have low2 := date2.1
  have top2 := date2.2
  have far2 := abs_sub_le (pitch j o n1) (pitch j o n2) z
  rw [abs_sub_comm (pitch j o n1) (pitch j o n2)] at far2
  obtain ⟨n3,on3,near3,s3,date3,mem3,_⟩ := hop (u:=c) init off on2 (by omega) start
    (by rify at low2 pos ⊢; linarith only [low2,pos])
    (by rify at top2 stop date pos ⊢; linarith only [top2,stop,date,pos])
    (by rify at top2 pos ⊢; linarith only [top2,pos]) mem2 (by omega)
  have g1 := gap_sites (m:=43) (by exact_mod_cast near1)
  have g2 := gap_sites (m:=43) (by exact_mod_cast near2)
  have g3 := gap_sites (m:=43) (by exact_mod_cast near3)
  exact ⟨n3,on3,by omega,by omega,s3,date3,mem3⟩

/-- A row warm at v was there before the strike. -/
theorem seen_before (init : j.startBirth) (off : ∀ y t, j.strike o a T y t → |y-z| ≤ 15*(j.s.B:ℤ))
    (before : j.clearBand o a p) (room : a+10*j.s.high ≤ l) (spent : Spent (g:=g) j o l p)
    (warm : ∀ i, Dusk.Bulk j.s i → belonging j.A o (pitch j o i) v ∧ 3000000000000 < Phase.phase j (pitch j o i) v)
    (date : c+24300000000*j.s.high = v) (cp : c+4*j.s.high ≤ p) (stop : v ≤ T) (long : l+26000000000000*j.s.high ≤ c) :
    Spine.Sightings j o l p := by
  have pos := Damage.positive j.s
  intro k on D side
  obtain ⟨i,ink,l1,l2,far,near⟩ := same_wing j o z side
  obtain ⟨n,onN,g1,g2,s,ds,mem⟩ := over init off (Onset.bulk ink).site far
    (by rify at room long pos ⊢; linarith only [room,long,pos]) date stop (warm i ink).1 (warm i ink).2
  have area : Coverage (g:=g) j o l p := (Damage.checked_from before).later room
  refine Spine.OneWing.wing (m:=5129) area (Span.floor room) spent s (near n g1 g2) side (by omega) (by omega) ?_
    (ds.2.trans cp) mem
  have := ds.1
  rify at this long pos ⊢; linarith only [this,long,pos]

end
end Gacs.Paper.Frontier.Cradle.Glass
#print axioms Gacs.Paper.Frontier.Cradle.Glass.seen_before
