module

public import Wait.Carry

/-! CLAUDE_1, 22 December 2026. §17.5. The two sides of a strike joined.
If a site of the old row was low, the row after the strike settles. If the old row was in
the second half of its period and the later row is young, the later row is captured. -/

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
variable {oY : ℤ} {oA oV : Time}
variable {g : Goal} {j : MachineStage g} {o : ℤ} {a b t v u w r p q z d s c E T A o' : Time}
    {i k n m l N : ℕ}

/-- A later date at which the whole row is young, and well past its cut. -/
def Far (j : MachineStage g) (o : ℤ) (A : Time) : Prop :=
  ∀ i, Dusk.Bulk j.s i → belonging j.A o (pitch j o i) A ∧
    Pace.threshold j.s ≤ Phase.phase j (pitch j o i) A ∧
      posAge j (pitch j o i) A+1000000000000*j.s.Q ≤ j.s.U

theorem Far.peak (f : Far j o A) : Onset.peak j o A := fun i h => ⟨(f i h).1,(f i h).2.1⟩

theorem first_cold (last : fullHeat j o A)
    (some : ¬∀ t ∈ Set.Icc (N:Time) A, fullHeat j o t) :
    ∃ m : ℕ, N ≤ m ∧ (m:Time)+1 ≤ A ∧ ¬fullHeat j o m := by
  push Not at some
  obtain ⟨t,date,cold⟩ := some
  have off : ¬fullHeat j o ⌊t⌋₊ := fun h => cold ((grid j o t).mpr h)
  have lt : ⌊t⌋₊+1 ≤ ⌊A⌋₊ := by
    refine Nat.succ_le_of_lt (lt_of_le_of_ne (Nat.floor_mono date.2) ?_)
    intro eq
    rw [eq] at off
    exact off ((grid j o A).mp last)
  have late := (Nat.cast_le (α:=Time)).mpr lt
  rw [Nat.cast_succ] at late
  exact ⟨⌊t⌋₊,Nat.le_floor date.1,late.trans (Nat.floor_le zero_le),off⟩

theorem Strip.rises (f : Strip j o d w E) (early : w+20000000000*j.s.high ≤ T)
    (TA : T ≤ A) (done : A ≤ E) (all : ∀ t ∈ Set.Icc T A, fullHeat j o t)
    (inside : Dusk.Bulk j.s i) : posAge j (pitch j o i) T ≤ posAge j (pitch j o i) A := by
  obtain ⟨n,cap⟩ := exists_nat_ge ((A:Time)/Pace.block j)
  have unit : (0:Time) < Pace.block j := zero_lt_one.trans_le (Pace.unitBlock j)
  have near : A ≤ T+(n:Time)*Pace.block j := ((div_le_iff₀ unit).mp cap).trans le_add_self
  exact (f.climb early inside n TA done (fun t h => all t ⟨h.1,h.2.le⟩ i inside)
    (all T ⟨le_rfl,TA⟩ i inside) near).2.1

/-- Low somewhere at N, and well past the cut at A : settled in between. -/
theorem Strip.settle_low (f : Strip j o d w E) (early : w+20000000000*j.s.high ≤ (N:Time))
    (long : (N:Time)+100000000000000000*j.s.high ≤ A) (done : A ≤ E) (far : Far j o A)
    (inside : Dusk.Bulk j.s i)
    (low : heated j o N i → 7*Phase.phase j (pitch j o i) N ≤ j.s.Q) :
    ∃ v, (N:Time) ≤ v ∧ v ≤ A ∧ candidate j.r j.h o v ∧ patient j.r j.h o v := by
  have wide := Debit.broadWidth j
  have big := large j
  have NA : (N:Time) ≤ A := le_self_add.trans long
  have warm := far.peak.heat
  by_cases all : ∀ t ∈ Set.Icc (N:Time) A, fullHeat j o t
  · have glow : Glow j o d w E N A := ⟨f,early,all,long,done⟩
    refine glow.settles inside ?_
    have hot := all N ⟨le_rfl,NA⟩ i inside
    have up := f.rises early NA done all inside
    have top := (far i inside).2.2
    have small := low hot
    change 7*min (posAge j (pitch j o i) N) (j.s.U-posAge j (pitch j o i) N) ≤ j.s.Q at small
    omega
  obtain ⟨m,Nm,mA,cold⟩ := first_cold warm all
  have Nm' : (N:Time) ≤ m := Nat.cast_le.mpr Nm
  rcases f.fresh (early.trans Nm') (by rwa [Nat.ceil_natCast]) mA done warm with
    ⟨v,mv,rest⟩|⟨k,ink,bad⟩
  · exact ⟨v,Nm'.trans mv,rest⟩
  exfalso
  have top := (far k ink).2.1
  change _ ≤ min (posAge j (pitch j o k) A) (j.s.U-posAge j (pitch j o k) A) at top
  unfold Pace.threshold at top
  omega

/-- The dates around a strike at b, with N some twenty five billion dwells after it. -/
structure Across (j : MachineStage g) (oY : ℤ) (oA oV : Time) (o' a b d w E : Time) (N : ℕ) : Prop extends Strip j oY d w E where
  band : j.protectedBand oY oA o' oV
  oa : o'+j.s.high ≤ a
  before : a+2*j.s.high ≤ b
  rows : Clear j oY a b
  bw : b ≤ w
  start : w+25000000000*j.s.high ≤ (N:Time)
  cost : (N:Time) ≤ b+30000000000*j.s.high
  stop : (N:Time) ≤ E
  tv : (N:Time) ≤ oV

namespace Across
variable (f : Across j oY oA oV o' a b d w E N)
include f

theorem early : w+20000000000*j.s.high ≤ (N:Time) :=
  (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) zero_le)).trans f.start

theorem body : members j.r j.h oY b := (f.rows b ⟨le_self_add.trans f.before,le_rfl⟩).1

theorem same (inside : Dusk.Bulk j.s i) (first : (N:Time) ≤ s+4200000000*j.s.high)
    (last : s ≤ N) (here : belonging j.A oY (pitch j oY i) s) :
    Phase.phase j (pitch j oY i) s ≤ Phase.phase j (pitch j oY i) b+300000000000000000000000000 ∧
    Phase.phase j (pitch j oY i) b ≤ Phase.phase j (pitch j oY i) s+300000000000000000000000000 := by
  have pos := Damage.positive j.s
  have start := f.start
  obtain ⟨c,eq⟩ := exists_add_of_le (show 11000000000*j.s.high ≤ (N:Time) from
    (mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans (le_add_self.trans start))
  rw [add_comm] at eq
  refine carry f.toStrip f.band f.oa f.before f.rows f.bw (c:=c) ?_ eq f.cost f.stop f.tv
    inside ?_ last here
  · rify at eq start pos ⊢; linarith only [eq,start,pos]
  rify at eq first pos ⊢; linarith only [eq,first,pos]

/-- A member far from the cut before the strike is a warm member after it. -/
theorem warm_at (inside : Dusk.Bulk j.s i)
    (hot : j.s.Q+2400000000000000000000000000 ≤ 8*Phase.phase j (pitch j oY i) b) :
    heated j oY N i := by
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
  have mem' : belonging j.A oY (pitch j oY i) p := by rw [eq]; exact mem
  have early : w+20000000000*j.s.high ≤ p := by
    rify at span start qp pos ⊢; linarith only [span,start,qp,pos]
  have ok (t : Time) (pt : p ≤ t) (tN : t ≤ N) (here : belonging j.A oY (pitch j oY i) t) :
      heated j oY t i := by
    have eq := f.same inside (by rify at span qp pt pos ⊢; linarith only [span,qp,pt,pos]) tN here
    exact ⟨here,by omega⟩
  have all (n : ℕ) : ∀ t, p ≤ t → t ≤ N → t ≤ p+(n:Time)*Pace.block j → heated j oY t i := by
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
    (far : Far j oY A) (inside : Dusk.Bulk j.s i)
    (low : 8*Phase.phase j (pitch j oY i) b ≤ j.s.Q+10000000000000000) :
    ∃ v, (N:Time) ≤ v ∧ v ≤ A ∧ candidate j.r j.h oY v ∧ patient j.r j.h oY v := by
  have wide := Debit.broadWidth j
  refine f.toStrip.settle_low f.early long done far inside fun hot => ?_
  have := (f.same inside le_self_add le_rfl hot.1).1
  omega

end Across

theorem age_step {s : Level} {m n : Age s} (t : |Fourteen.offset m n| ≤ 1) :
    |Fourteen.offset n m| ≤ 1 ∧
      ((n.val ≤ m.val+1 ∧ m.val ≤ n.val+1) ∨ (m.val = 0 ∨ n.val = 0)) := by
  have l := long_age s
  have : NeZero s.U := ⟨by omega⟩
  have r : Fourteen.offset n m = - Fourteen.offset m n := by
    apply (ZMod.valMinAbs_spec _ _).mpr
    have z : ((Fourteen.offset m n:ℤ):ZMod s.U) =
        (n.val:ZMod s.U) - (m.val:ZMod s.U) := (Eight.representative _).2.2
    rw [abs_le] at t
    exact ⟨by rw [Int.cast_neg,z,neg_sub], ⟨by omega, by omega⟩⟩
  have back : |Fourteen.offset n m| ≤ 1 := by rw [r,abs_neg]; exact t
  refine ⟨back,?_⟩
  have a := ordinary_upper t
  have b := ordinary_upper back
  unfold reverseCut at *
  omega

/-- A member far from its cut loses at most sixty billion ages in thirty billion dwells. -/
theorem keep_age (run : MemberRun j.A (pitch j o i) b T) (span : T ≤ b+30000000000*j.s.high)
    (deep : 100000000000 ≤ Phase.phase j (pitch j o i) b) :
    posAge j (pitch j o i) b ≤ posAge j (pitch j o i) T+60000000002 := by
  obtain ⟨grid⟩ := PairGrid.build j.ground.regular.finite (pitch j o i) (pitch j o i) run.first
  have cap := j.grid_span run grid (n:=30000000000) (by simpa using span)
  let p (i' : ℕ) := (j.A.F (j.h (pitch j o i) (grid.date i'))).age
  have deep' : 100000000000 ≤ min (p 0).val (j.s.U-(p 0).val) := by
    simp only [p,grid.first]; exact deep
  have back (n : ℕ) (l : n ≤ grid.n) : (p 0).val ≤ (p n).val+n ∧ (p n).val ≤ (p 0).val+n := by
    induction n with
    | zero => exact ⟨le_rfl,le_rfl⟩
    | succ n ih =>
      have prev := ih (Nat.le_of_succ_le l)
      obtain ⟨turned,next⟩ := age_step (m:=p n) (n:=p (n+1)) (j.pin_step run grid l)
      have step := Phase.charge (j.pin_step run grid l)
      change min (p (n+1)).val (j.s.U-(p (n+1)).val) ≤ min (p n).val (j.s.U-(p n).val)+1 at step
      have b1 : (p n).val < j.s.U := (p n).isLt
      have b2 : (p (n+1)).val < j.s.U := (p (n+1)).isLt
      rcases next with h|h|h
      · omega
      · omega
      exfalso
      have low := Phase.charge (m:=p (n+1)) (n:=p n) turned
      change min (p n).val (j.s.U-(p n).val) ≤ min (p (n+1)).val (j.s.U-(p (n+1)).val)+1 at low
      omega
  have fin := (back grid.n le_rfl).1
  simp only [p,grid.first,grid.last] at fin
  change (j.A.F (j.h (pitch j o i) b)).age.val ≤ (j.A.F (j.h (pitch j o i) T)).age.val+_
  omega

namespace Across
variable (f : Across j oY oA oV o' a b d w E N)
include f

/-- Some inner member of an old row is still old after the strike. -/
theorem elder (old : j.s.U ≤ (stateRow j.r j.h oY b (j.s.Q/2)).age.val+100000000000*j.s.Q) :
    ∃ k, Dusk.Bulk j.s k ∧ j.s.U ≤ posAge j (pitch j oY k) N+100000000002*j.s.Q := by
  have wide := Debit.broadWidth j
  have big := large j
  have row := f.rows b ⟨le_self_add.trans f.before,le_rfl⟩
  have bN : b ≤ (N:Time) := f.bw.trans (le_self_add.trans f.start)
  obtain ⟨k,pick,live⟩ := survive (k:=300000000000) (l:=900000000000) f.band f.oa f.before
    f.rows bN f.cost f.tv (by unfold Stage.inside; omega) (by unfold Stage.inside; omega) (by omega)
  have inside : Dusk.Bulk j.s k := by unfold Dusk.Bulk; omega
  have site := (bulk inside).site
  have flat := pitch_distance (n:=j.s.Q/2+1) row.1.2.1 site _
    (by omega : j.s.Q/2 < j.s.Q) (by omega) (by omega)
  have off := row.2 k site
  refine ⟨k,inside,?_⟩
  have keep := keep_age (live N ⟨bN,le_rfl⟩).2 f.cost (by
    change _ ≤ min (stateRow j.r j.h oY b k).age.val (j.s.U-(stateRow j.r j.h oY b k).age.val)
    omega)
  change (stateRow j.r j.h oY b k).age.val ≤ _ at keep
  omega

/-- An old row before the strike and a young one later: captured in between. -/
theorem captured_old (old : j.s.U ≤ (stateRow j.r j.h oY b (j.s.Q/2)).age.val+100000000000*j.s.Q)
    (ready : Nineteen.reserve j.s j.L j.h oY b) (NA : (N:Time) ≤ A) (done : A ≤ E)
    (far : Far j oY A) (near : A+j.s.high ≤ b+j.s.next.high) :
    ∃ c, b ≤ c+j.s.high ∧ c ≤ A ∧ captures j.r j.h oY c := by
  have wide := Debit.broadWidth j
  have big := large j
  have pos := Damage.positive j.s
  have warm := far.peak.heat
  have bN : b ≤ (N:Time) := f.bw.trans (le_self_add.trans f.start)
  have row := f.rows b ⟨le_self_add.trans f.before,le_rfl⟩
  obtain ⟨k,ink,held⟩ := f.elder old
  have top := (far k ink).2.2
  have mid : j.s.Q/2 < j.s.Q := by omega
  have turned : ¬∀ t ∈ Set.Icc (N:Time) A, fullHeat j oY t := by
    intro all
    have := f.toStrip.rises f.early NA done all ink
    omega
  have finish (m : ℕ) (Nm : N ≤ m) (mA : (m:Time)+1 ≤ A) (cold : ¬fullHeat j oY m)
      (z : Time) (bz : b ≤ z+j.s.high) (zm : z ≤ m) (anchor : Nineteen.anchor j.r j.h oY z)
      (entry : candidate j.r j.h oY z) : ∃ c, b ≤ c+j.s.high ∧ c ≤ A ∧ captures j.r j.h oY c := by
    have reach : A ≤ z+j.s.next.high := by
      rify at near bz ⊢; linarith only [near,bz]
    obtain ⟨c,zc,cA,got⟩ := f.toStrip.between (f.early.trans (Nat.cast_le.mpr Nm))
      (by rwa [Nat.ceil_natCast]) mA done far.peak zm anchor entry reach
    exact ⟨c,bz.trans (add_le_add zc le_rfl),cA,got⟩
  by_cases high : highRow j.r j.h oY b
  · obtain ⟨z,zb,recent,entry,mem,same⟩ :=
      Stage.WindowCost.LiveWindow.stamp (j:=j) ready row.1
    obtain ⟨m,Nm,mA,cold⟩ := first_cold warm turned
    refine finish m Nm mA cold z recent.le ((zb.trans bN).trans (Nat.cast_le.mpr Nm))
      (.inr ⟨mem,?_⟩) entry
    unfold highRow at high ⊢
    rw [same z ⟨le_rfl,zb⟩]
    exact high
  have band (i) (inside : Dusk.Bulk j.s i) :
      2*j.s.Q ≤ 8*Phase.phase j (pitch j oY i) b+100 := by
    have site := (bulk inside).site
    have one := pitch_distance (n:=j.s.Q/2+1) row.1.2.1 site _ mid (by omega) (by omega)
    have two := pitch_distance (n:=j.s.Q/2+1) row.1.2.1 mid _ site (by omega) (by omega)
    change ¬4*j.s.U ≤ 4*(stateRow j.r j.h oY b (j.s.Q/2)).age.val+3*j.s.Q at high
    change _ ≤ 8*min (stateRow j.r j.h oY b i).age.val
      (j.s.U-(stateRow j.r j.h oY b i).age.val)+100
    omega
  have hot : fullHeat j oY N := fun i inside => f.warm_at inside (by have := band i inside; omega)
  obtain ⟨m,Nm,mA,cold,all⟩ := f.toStrip.turn f.early hot NA done ink (by omega)
  have Nm' : N ≤ m := (Nat.cast_lt.mp Nm).le
  have mA' : (m:Time)+1 ≤ A := by
    have le := Nat.le_floor mA
    have ne : m ≠ ⌊A⌋₊ := fun eq => cold (by rw [eq]; exact (grid j oY A).mp warm)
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
  have low : ¬j.s.Q ≤ 8*Phase.phase j (pitch j oY i) m := fun h => lost ⟨up.1,h⟩
  change ¬j.s.Q ≤ 8*min (posAge j (pitch j oY i) m) (j.s.U-posAge j (pitch j oY i) m) at low
  change _ ≤ min (posAge j (pitch j oY i) N) (j.s.U-posAge j (pitch j oY i) N)+_ at one
  omega

end Across
end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust

#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.Across.low_before
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.Across.warm_at
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.Across.captured_old
