module

public import Sound23.Carry
public import Wait.Across

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open Ridge Ridge.Barrier Damage
open Stage.Doom
open Spine Spine.Passage.Chain
open Cradle.Glass.Onset (fullHeat bulk grid heated)
variable {g : Goal} {j : MachineStage g} {o : ℤ} {a b t v u w r p q z d s c E T A o' : Time}
    {i k n m l N : ℕ}

structure Bridge (e : LocalWindow j) (o' a b d w E : Time) (N : ℕ) : Prop extends Strip j e.y d w E where
  band : j.protectedBand e.y e.a o' e.v
  oa : o'+j.s.high ≤ a
  before : a+2*j.s.high ≤ b
  rows : Clear j e.y a b
  bw : b ≤ w
  start : w+25000000000*j.s.high ≤ (N:Time)
  cost : (N:Time) ≤ b+30000000000*j.s.high
  stop : (N:Time) ≤ E
  tv : (N:Time) ≤ e.v

namespace Bridge
variable {e : LocalWindow j} (f : Bridge e o' a b d w E N)
include f

theorem early : w+20000000000*j.s.high ≤ (N:Time) :=
  (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) zero_le)).trans f.start

theorem body : members j.r j.h e.y b := (f.rows b ⟨le_self_add.trans f.before,le_rfl⟩).1

theorem same (inside : Dusk.Bulk j.s i) (first : (N:Time) ≤ s+4200000000*j.s.high)
    (last : s ≤ N) (here : belonging j.A e.y (pitch j e.y i) s) :
    Phase.phase j (pitch j e.y i) s ≤ Phase.phase j (pitch j e.y i) b+300000000000000000000000000 ∧
    Phase.phase j (pitch j e.y i) b ≤ Phase.phase j (pitch j e.y i) s+300000000000000000000000000 := by
  have pos := Damage.positive j.s
  have start := f.start
  obtain ⟨c,eq⟩ := exists_add_of_le (show 11000000000*j.s.high ≤ (N:Time) from
    (mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans (le_add_self.trans start))
  rw [add_comm] at eq
  refine carryWindow e f.toStrip f.band f.oa f.before f.rows f.bw (c:=c) ?_ eq f.cost f.stop f.tv
    inside ?_ last here
  · rify at eq start pos ⊢; linarith only [eq,start,pos]
  rify at eq first pos ⊢; linarith only [eq,first,pos]

/-- A member far from the cut before the strike is a warm member after it. -/
theorem warm_at (inside : Dusk.Bulk j.s i)
    (hot : j.s.Q+2400000000000000000000000000 ≤ 8*Phase.phase j (pitch j e.y i) b) :
    heated j e.y N i := by
  have pos := Damage.positive j.s
  have start := f.start
  obtain ⟨m,lo,hi,dir,eq⟩ := (bulk inside).position
  obtain ⟨q,span⟩ := exists_add_of_le (show 4000000000*j.s.high ≤ (N:Time) from
    (mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans (le_add_self.trans start))
  rw [add_comm] at span
  obtain ⟨p,_,qp,pq,mem⟩ := Phase.Flank.later (f.toStrip.flank lo hi dir) (k:=m)
    (by unfold Stage.around; omega) (v:=q)
    (by rify at span start pos ⊢; linarith only [span,start,pos])
    ((by rw [span]; exact le_self_add : q ≤ (N:Time)).trans f.stop)
  rw [← span] at pq
  have mem' : belonging j.A e.y (pitch j e.y i) p := by rw [eq]; exact mem
  have early : w+20000000000*j.s.high ≤ p := by
    rify at span start qp pos ⊢; linarith only [span,start,qp,pos]
  have ok (t : Time) (pt : p ≤ t) (tN : t ≤ N) (here : belonging j.A e.y (pitch j e.y i) t) :
      heated j e.y t i := by
    have eq := f.same inside (by rify at span qp pt pos ⊢; linarith only [span,qp,pt,pos]) tN here
    exact ⟨here,by omega⟩
  have all (n : ℕ) : ∀ t, p ≤ t → t ≤ N → t ≤ p+(n:Time)*Pace.block j → heated j e.y t i := by
    induction n with
    | zero =>
      intro t pt tN near
      rw [Nat.cast_zero,zero_mul,add_zero] at near
      obtain rfl := le_antisymm pt near
      exact ok p le_rfl tN mem'
    | succ n ih =>
      intro t pt tN near
      rcases le_total t (p+(n:Time)*Pace.block j) with h|h
      · exact ih t pt tN h
      have c := ih _ le_self_add (h.trans tN) le_rfl
      refine ok t pt tN (f.toStrip.rise (early.trans le_self_add) inside c h ?_ (tN.trans f.stop)).1
      rwa [Nat.cast_succ,add_mul,one_mul,←add_assoc] at near
  refine all 40 N pq le_rfl ?_
  unfold Pace.block
  push_cast
  rify at span qp pos ⊢; linarith only [span,qp,pos]

/-- A low site just before the strike: the row after it settles. -/
theorem low_before (long : (N:Time)+100000000000000000*j.s.high ≤ A) (done : A ≤ E)
    (far : Far j e.y A) (inside : Dusk.Bulk j.s i)
    (low : 8*Phase.phase j (pitch j e.y i) b ≤ j.s.Q+10000000000000000) :
    ∃ v, (N:Time) ≤ v ∧ v ≤ A ∧ candidate j.r j.h e.y v ∧ patient j.r j.h e.y v := by
  have wide := Debit.broadWidth j
  refine f.toStrip.settle_low f.early long done far inside fun hot => ?_
  have := (f.same inside le_self_add le_rfl hot.1).1
  omega

end Bridge

namespace Bridge
variable {e : LocalWindow j} (f : Bridge e o' a b d w E N)
include f

/-- Some inner member of an old row is still old after the strike. -/
theorem elder (old : j.s.U ≤ (stateRow j.r j.h e.y b (j.s.Q/2)).age.val+100000000000*j.s.Q) :
    ∃ k, Dusk.Bulk j.s k ∧ j.s.U ≤ posAge j (pitch j e.y k) N+100000000002*j.s.Q := by
  have wide := Debit.broadWidth j
  have big := large j
  have row := f.rows b ⟨le_self_add.trans f.before,le_rfl⟩
  have bN : b ≤ (N:Time) := f.bw.trans (le_self_add.trans f.start)
  obtain ⟨k,pick,live⟩ := surviveWindow (k:=300000000000) (l:=900000000000) e f.band f.oa f.before
    f.rows bN f.cost f.tv (by unfold Stage.inside; omega) (by unfold Stage.inside; omega) (by omega)
  have inside : Dusk.Bulk j.s k := by unfold Dusk.Bulk; omega
  have site := (bulk inside).site
  have flat := pitch_distance (n:=j.s.Q/2+1) row.1.2.1 site _
    (by omega : j.s.Q/2 < j.s.Q) (by omega) (by omega)
  have off := row.2 k site
  refine ⟨k,inside,?_⟩
  have keep := keep_age (live N ⟨bN,le_rfl⟩).2 f.cost (by
    change _ ≤ min (stateRow j.r j.h e.y b k).age.val (j.s.U-(stateRow j.r j.h e.y b k).age.val)
    omega)
  change (stateRow j.r j.h e.y b k).age.val ≤ _ at keep
  omega

/-- An old row before the strike and a young one later: captured in between. -/
theorem captured_old (old : j.s.U ≤ (stateRow j.r j.h e.y b (j.s.Q/2)).age.val+100000000000*j.s.Q)
    (ready : Nineteen.reserve j.s j.L j.h e.y b) (NA : (N:Time) ≤ A) (done : A ≤ E)
    (far : Far j e.y A) (near : A+j.s.high ≤ b+j.s.next.high) :
    ∃ c, b ≤ c+j.s.high ∧ c ≤ A ∧ captures j.r j.h e.y c := by
  have wide := Debit.broadWidth j
  have big := large j
  have pos := Damage.positive j.s
  have warm := far.peak.heat
  have bN : b ≤ (N:Time) := f.bw.trans (le_self_add.trans f.start)
  have row := f.rows b ⟨le_self_add.trans f.before,le_rfl⟩
  obtain ⟨k,ink,held⟩ := f.elder old
  have top := (far k ink).2.2
  have mid : j.s.Q/2 < j.s.Q := by omega
  have turned : ¬∀ t ∈ Set.Icc (N:Time) A, fullHeat j e.y t := by
    intro all
    have := f.toStrip.rises f.early NA done all ink
    omega
  have finish (m : ℕ) (Nm : N ≤ m) (mA : (m:Time)+1 ≤ A) (cold : ¬fullHeat j e.y m)
      (z : Time) (bz : b ≤ z+j.s.high) (zm : z ≤ m) (anchor : Nineteen.anchor j.r j.h e.y z)
      (entry : candidate j.r j.h e.y z) : ∃ c, b ≤ c+j.s.high ∧ c ≤ A ∧ captures j.r j.h e.y c := by
    have reach : A ≤ z+j.s.next.high := by
      rify at near bz ⊢; linarith only [near,bz]
    obtain ⟨c,zc,cA,got⟩ := f.toStrip.between (f.early.trans (Nat.cast_le.mpr Nm))
      (by rwa [Nat.ceil_natCast]) mA done far.peak zm anchor entry reach
    exact ⟨c,bz.trans (add_le_add zc le_rfl),cA,got⟩
  by_cases high : highRow j.r j.h e.y b
  · obtain ⟨z,zb,recent,entry,mem,same⟩ :=
      Stage.WindowCost.LiveWindow.stamp (j:=j) ready row.1
    obtain ⟨m,Nm,mA,cold⟩ := first_cold warm turned
    refine finish m Nm mA cold z recent.le ((zb.trans bN).trans (Nat.cast_le.mpr Nm))
      (.inr ⟨mem,?_⟩) entry
    unfold highRow at high ⊢
    rw [same z ⟨le_rfl,zb⟩]
    exact high
  have band (i) (inside : Dusk.Bulk j.s i) :
      2*j.s.Q ≤ 8*Phase.phase j (pitch j e.y i) b+100 := by
    have site := (bulk inside).site
    have one := pitch_distance (n:=j.s.Q/2+1) row.1.2.1 site _ mid (by omega) (by omega)
    have two := pitch_distance (n:=j.s.Q/2+1) row.1.2.1 mid _ site (by omega) (by omega)
    change ¬4*j.s.U ≤ 4*(stateRow j.r j.h e.y b (j.s.Q/2)).age.val+3*j.s.Q at high
    change _ ≤ 8*min (stateRow j.r j.h e.y b i).age.val
      (j.s.U-(stateRow j.r j.h e.y b i).age.val)+100
    omega
  have hot : fullHeat j e.y N := fun i inside => f.warm_at inside (by have := band i inside; omega)
  obtain ⟨m,Nm,mA,cold,all⟩ := f.toStrip.turn f.early hot NA done ink (by omega)
  have Nm' : N ≤ m := (Nat.cast_lt.mp Nm).le
  have mA' : (m:Time)+1 ≤ A := by
    have le := Nat.le_floor mA
    have ne : m ≠ ⌊A⌋₊ := fun eq => cold (by rw [eq]; exact (grid j e.y A).mp warm)
    have := (Nat.cast_le (α:=Time)).mpr (show m+1 ≤ ⌊A⌋₊ from lt_of_le_of_ne le ne)
    rw [Nat.cast_succ] at this
    exact this.trans (Nat.floor_le zero_le)
  by_cases room : (N:Time)+100000000000000000*j.s.high+1 ≤ (m:Time)
  · obtain ⟨z,Nz,zm,entry,anchor⟩ := f.toStrip.crest f.early room (mA.trans done) cold all
    exact finish m Nm' mA' cold z ((bN.trans Nz).trans le_self_add) zm.le anchor entry
  exfalso
  unfold fullHeat at cold
  push Not at cold
  obtain ⟨i,inside,lost⟩ := cold
  have close : (m:Time) ≤ (N:Time)+((1000000000:ℕ):Time)*Pace.block j := by
    have unit := Shoulder.unit j
    unfold Pace.block
    push_cast
    push Not at room
    rify at room unit pos ⊢
    linarith only [room,unit,pos]
  have up := f.toStrip.climb f.early inside 1000000000 Nm.le (mA.trans done)
    (fun t h => all t h i inside) (hot i inside) close
  have one := (f.same inside le_self_add le_rfl (hot i inside).1).2
  have two := band i inside
  have low : ¬j.s.Q ≤ 8*Phase.phase j (pitch j e.y i) m := fun h => lost ⟨up.1,h⟩
  change ¬j.s.Q ≤ 8*min (posAge j (pitch j e.y i) m) (j.s.U-posAge j (pitch j e.y i) m) at low
  change _ ≤ min (posAge j (pitch j e.y i) N) (j.s.U-posAge j (pitch j e.y i) N)+_ at one
  omega

end Bridge


end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
