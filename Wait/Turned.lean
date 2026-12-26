module

public import Wait.Across

/-! CLAUDE_1, 22 December 2026. §17.5. A row that turned over before the strike.
It left an anchored candidate behind. Either the new row was captured already, or some
site is still low just before the strike, and then the row after the strike settles. -/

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
variable {g : Goal} {j : MachineStage g} {o : ℤ} {a b t v u w r p q z d s c E T A o' d₀ w₀ : Time}
    {i k n m l N M : ℕ}

theorem Strip.stamp_high (f : Strip j o d w E) (early : w+20000000000*j.s.high ≤ s) (done : s ≤ E)
    (row : members j.r j.h o s) (high : highRow j.r j.h o s) :
    ∃ z, s ≤ z+j.s.high ∧ z ≤ s ∧ candidate j.r j.h o z ∧ Nineteen.anchor j.r j.h o z := by
  obtain ⟨z,zs,recent,entry,mem,same⟩ :=
    Stage.WindowCost.LiveWindow.stamp (j:=j) (f.reserve early done) row
  refine ⟨z,recent.le,zs,entry,.inr ⟨mem,?_⟩⟩
  unfold highRow at high ⊢
  rw [same z ⟨le_rfl,zs⟩]
  exact high

/-- An old row at M and a young row at b in one clean strip: there is an anchored
candidate, followed by a cold date. -/
theorem Strip.left_anchor (f : Strip j o d w E) (early : w+20000000000*j.s.high ≤ (M:Time))
    (Mb : (M:Time) ≤ b) (done : b ≤ E) (row : members j.r j.h o M)
    (old : j.s.U ≤ (stateRow j.r j.h o M (j.s.Q/2)).age.val+4003*j.s.Q)
    (last : members j.r j.h o b)
    (young : (stateRow j.r j.h o b (j.s.Q/2)).age.val+100000000000*j.s.Q < j.s.U) :
    ∃ (z : Time) (m : ℕ), (M:Time) ≤ z+j.s.high ∧ z ≤ m ∧ M ≤ m ∧ (m:Time) ≤ b ∧
      candidate j.r j.h o z ∧ Nineteen.anchor j.r j.h o z ∧ ¬fullHeat j o m := by
  have wide := Debit.broadWidth j
  have big := large j
  have pos := Damage.positive j.s
  have mid : j.s.Q/2 < j.s.Q := by omega
  have flat (i) (site : i < j.s.Q) :
      posAge j (pitch j o i) M ≤ (stateRow j.r j.h o M (j.s.Q/2)).age.val+(j.s.Q/2+1) ∧
      (stateRow j.r j.h o M (j.s.Q/2)).age.val ≤ posAge j (pitch j o i) M+(j.s.Q/2+1) :=
    ⟨pitch_distance row.2.1 mid _ site (by omega) (by omega),
      pitch_distance row.2.1 site _ mid (by omega) (by omega)⟩
  have highest (i) (inside : Dusk.Bulk j.s i)
      (near : 8*(j.s.U-posAge j (pitch j o i) M) ≤ j.s.Q+16000000000000000) :
      highRow j.r j.h o M := by
    have := flat i (bulk inside).site
    change 4*j.s.U ≤ 4*(stateRow j.r j.h o M (j.s.Q/2)).age.val+3*j.s.Q
    omega
  by_cases hot : fullHeat j o M
  swap
  · have cold := hot
    unfold fullHeat at hot
    push Not at hot
    obtain ⟨i,inside,lost⟩ := hot
    have site := (bulk inside).site
    have low : ¬j.s.Q ≤ 8*Phase.phase j (pitch j o i) M := fun h => lost ⟨Sprout.stamped row.cohort site,h⟩
    change ¬j.s.Q ≤ 8*min (posAge j (pitch j o i) M) (j.s.U-posAge j (pitch j o i) M) at low
    have := flat i site
    obtain ⟨z,Mz,zM,entry,anchor⟩ := f.stamp_high early (Mb.trans done) row
      (highest i inside (by omega))
    exact ⟨z,M,Mz,zM,le_rfl,Mb,entry,anchor,cold⟩
  have ink : Dusk.Bulk j.s 1000 := by unfold Dusk.Bulk; omega
  have site := (bulk ink).site
  have fall := pitch_distance (n:=j.s.Q/2+1) last.2.1 mid _ site (by omega) (by omega)
  have start := flat 1000 site
  obtain ⟨m,Mm,mb,cold,all⟩ := f.turn early hot Mb done ink (by
    change (stateRow j.r j.h o b 1000).age.val < _
    omega)
  have Mm' : M ≤ m := (Nat.cast_lt.mp Mm).le
  by_cases room : (M:Time)+100000000000000000*j.s.high+1 ≤ (m:Time)
  · obtain ⟨z,Mz,zm,entry,anchor⟩ := f.crest early room (mb.trans done) cold all
    exact ⟨z,m,Mz.trans le_self_add,zm.le,Mm',mb,entry,anchor,cold⟩
  have off := cold
  unfold fullHeat at off
  push Not at off
  obtain ⟨i,inside,lost⟩ := off
  have close : (m:Time) ≤ (M:Time)+((1000000000:ℕ):Time)*Pace.block j := by
    have unit := Shoulder.unit j
    unfold Pace.block
    push_cast
    push Not at room
    rify at room unit pos ⊢
    linarith only [room,unit,pos]
  have up := f.climb early inside 1000000000 Mm.le (mb.trans done)
    (fun t h => all t h i inside) (hot i inside) close
  have low : ¬j.s.Q ≤ 8*Phase.phase j (pitch j o i) m := fun h => lost ⟨up.1,h⟩
  change ¬j.s.Q ≤ 8*min (posAge j (pitch j o i) m) (j.s.U-posAge j (pitch j o i) m) at low
  have level := flat i (bulk inside).site
  obtain ⟨z,Mz,zM,entry,anchor⟩ := f.stamp_high early (Mb.trans done) row
    (highest i inside (by omega))
  exact ⟨z,m,Mz,zM.trans Mm.le,Mm',mb,entry,anchor,cold⟩

/-- What a row that turned over leaves just before the strike. -/
theorem Strip.turned_before (f : Strip j o d w E) (early : w+20000000000*j.s.high ≤ (M:Time))
    (Mb : (M:Time) ≤ b) (done : b ≤ E) (row : members j.r j.h o M)
    (old : j.s.U ≤ (stateRow j.r j.h o M (j.s.Q/2)).age.val+4003*j.s.Q)
    (last : members j.r j.h o b)
    (young : (stateRow j.r j.h o b (j.s.Q/2)).age.val+100000000000*j.s.Q < j.s.U)
    (near : b+j.s.high ≤ (M:Time)+j.s.next.high) :
    (∃ c, (M:Time) ≤ c+j.s.high ∧ c ≤ b ∧ captures j.r j.h o c) ∨
    ∃ z i, (M:Time) ≤ z+j.s.high ∧ z ≤ b ∧ candidate j.r j.h o z ∧ Nineteen.anchor j.r j.h o z ∧
      Dusk.Bulk j.s i ∧ 8*Phase.phase j (pitch j o i) b ≤ j.s.Q+10000000000000000 := by
  obtain ⟨z,m,Mz,zm,Mm,mb,entry,anchor,cold⟩ :=
    f.left_anchor early Mb done row old last young
  have zb := zm.trans mb
  by_cases warm : fullHeat j o b
  swap
  · unfold fullHeat at warm
    push Not at warm
    obtain ⟨i,inside,lost⟩ := warm
    have low : ¬j.s.Q ≤ 8*Phase.phase j (pitch j o i) b := fun h =>
      lost ⟨Sprout.stamped last.cohort (bulk inside).site,h⟩
    exact .inr ⟨z,i,Mz,zb,entry,anchor,inside,by omega⟩
  have late : (m:Time)+1 ≤ b := by
    have le := Nat.le_floor mb
    have ne : m ≠ ⌊b⌋₊ := fun eq => cold (by rw [eq]; exact (grid j o b).mp warm)
    have := (Nat.cast_le (α:=Time)).mpr (show m+1 ≤ ⌊b⌋₊ from lt_of_le_of_ne le ne)
    rw [Nat.cast_succ] at this
    exact this.trans (Nat.floor_le zero_le)
  rcases f.fresh (early.trans (Nat.cast_le.mpr Mm)) (by rwa [Nat.ceil_natCast]) late done warm with
    ⟨v,mv,vb,cand,full⟩|⟨i,inside,low⟩
  · have reach : v ≤ z+j.s.next.high := by
      rify at vb near Mz ⊢; linarith only [vb,near,Mz]
    obtain ⟨c,zc,cv,stamp,_⟩ := Nineteen.first_packet j.gridline entry anchor
      (zm.trans mv) reach cand full
    exact .inl ⟨c,Mz.trans (add_le_add zc le_rfl),cv.trans vb,stamp⟩
  exact .inr ⟨z,i,Mz,zb,entry,anchor,inside,
    (Nat.mul_le_mul_left _ (min_le_left _ _)).trans low⟩

/-- **A strike on an intact row.** If the row was old at M, whole and away from its cut just
before the strike, and the row at A is young, then a new row was captured in between. -/
theorem Across.captured (f : Across j oY oA oV o' a b d w E N)
    (g₀ : Strip j oY d₀ w₀ b) (early : w₀+20000000000*j.s.high ≤ (M:Time)) (Mb : (M:Time) ≤ b)
    (row : members j.r j.h oY M)
    (old : j.s.U ≤ (stateRow j.r j.h oY M (j.s.Q/2)).age.val+4003*j.s.Q)
    (long : (N:Time)+100000000000000000*j.s.high ≤ A) (done : A ≤ E) (far : Far j oY A)
    (near : A+j.s.high ≤ (M:Time)+j.s.next.high) :
    ∃ c, (M:Time) ≤ c+j.s.high ∧ c ≤ A ∧ captures j.r j.h oY c := by
  have NA : (N:Time) ≤ A := le_self_add.trans long
  have bN : b ≤ (N:Time) := f.bw.trans (le_self_add.trans f.start)
  by_cases half : j.s.U ≤ (stateRow j.r j.h oY b (j.s.Q/2)).age.val+100000000000*j.s.Q
  · obtain ⟨c,bc,cA,got⟩ := f.captured_old half (g₀.reserve (early.trans Mb) le_rfl) NA done far
      (near.trans (add_le_add_left Mb _))
    exact ⟨c,Mb.trans bc,cA,got⟩
  rcases g₀.turned_before early Mb le_rfl row old f.body (by omega)
      ((add_le_add (bN.trans NA) le_rfl).trans near) with ⟨c,Mc,cb,got⟩|⟨z,i,Mz,zb,entry,anchor,inside,low⟩
  · exact ⟨c,Mc,cb.trans (bN.trans NA),got⟩
  obtain ⟨v,Nv,vA,cand,full⟩ := f.low_before long done far inside low
  have reach : v ≤ z+j.s.next.high := by
    rify at vA near Mz ⊢; linarith only [vA,near,Mz]
  obtain ⟨c,zc,cv,stamp,_⟩ := Nineteen.first_packet j.gridline entry anchor
    ((zb.trans bN).trans Nv) reach cand full
  exact ⟨c,Mz.trans (add_le_add zc le_rfl),cv.trans vA,stamp⟩

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust

#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.Across.captured
