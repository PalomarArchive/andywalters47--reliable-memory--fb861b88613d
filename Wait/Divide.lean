module

public import Wait.Long

/-! CLAUDE_1, 22 December 2026. §16.4 → §17.5. A strike in the middle of a period. The run
before it and the run after it are a paid pair up to the date t where the row is next to its
cut again. A long wait after t would bring a new capture. -/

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
open Cradle.Glass.Onset (bulk)
variable {g : Goal} {j : MachineStage g} {o : ℤ} {a₀ a b t u v w d E A T : Time}
    {i k n m N M X K : ℕ}

theorem half_large (j : MachineStage g) :
    100000000000000000000000000000000*j.s.high ≤ halfRead j.s := by
  unfold halfRead
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Debit.broadWidth j) zero_le

/-- An old row in a clean strip and a later hot full row: captured in between. -/
theorem Strip.renewed (f : Strip j o d w E) (early : w+20000000000*j.s.high ≤ (M:Time))
    (MA : (M:Time) ≤ A) (done : A ≤ E) (row : members j.r j.h o M)
    (old : j.s.U ≤ (stateRow j.r j.h o M (j.s.Q/2)).age.val+4003*j.s.Q)
    (rowA : cohort j.r j.h o A) (heat : hot j o A)
    (span : A ≤ (M:Time)+4*length j.s) :
    ∃ c, (M:Time) ≤ c+j.s.high ∧ c ≤ A ∧ captures j.r j.h o c := by
  have wide := Debit.broadWidth j
  have big := large j
  have pos := Damage.positive j.s
  have half := half_large j
  have next := Stage.passage_room j.s (Assembly.receiver.room g)
  have mid : j.s.Q/2 < j.s.Q := by omega
  have warm : fullHeat j o A := fun k ink =>
    ⟨Sprout.stamped rowA (bulk ink).site,by have := heat k (bulk ink).site; omega⟩
  have ink : Dusk.Bulk j.s 1000 := by unfold Dusk.Bulk; omega
  have site := (bulk ink).site
  obtain ⟨i,inside,small⟩ := f.low_end (K:=4000000000000000000*j.s.Q) (X:=2*j.s.Q)
    early MA done warm (by
      unfold length at span
      unfold Pace.block
      unfold halfRead at span half
      push_cast
      rify at span half pos ⊢; linarith only [span,half,pos]) (by omega) fun _ all => by
    exfalso
    have up := f.rises early MA done all ink
    have one := pitch_distance (n:=j.s.Q/2+1) row.2.1 site _ mid (by omega) (by omega)
    have top := heat 1000 site
    change (stateRow j.r j.h o M 1000).age.val ≤ posAge j (pitch j o 1000) A at up
    change _ ≤ min (posAge j (pitch j o 1000) A) (j.s.U-posAge j (pitch j o 1000) A) at top
    omega
  have good := far_low rowA heat inside (by omega)
  have mem := one_period rowA warm
  have level := pitch_distance (n:=j.s.Q) mem.2.1 (bulk inside).site _ mid
    (by have := (bulk inside).site; omega) (by have := (bulk inside).site; omega)
  change (stateRow j.r j.h o A (j.s.Q/2)).age.val ≤ posAge j (pitch j o i) A+_ at level
  obtain ⟨z,m,Mz,zm,Mm,mA,entry,anchor,cold⟩ :=
    f.left_anchor early MA done row old mem (by omega)
  have late : (m:Time)+1 ≤ A := by
    have le := Nat.le_floor mA
    have ne : m ≠ ⌊A⌋₊ := fun eq => cold (by rw [eq]; exact (grid j o A).mp warm)
    have := (Nat.cast_le (α:=Time)).mpr (show m+1 ≤ ⌊A⌋₊ from lt_of_le_of_ne le ne)
    rw [Nat.cast_succ] at this
    exact this.trans (Nat.floor_le zero_le)
  obtain ⟨c,zc,cA,got⟩ := f.between (early.trans (Nat.cast_le.mpr Mm))
    (by rwa [Nat.ceil_natCast]) late done good.peak zm anchor entry (by
      unfold length at span
      rify at span Mz half next pos ⊢; linarith only [span,Mz,half,next,pos])
  exact ⟨c,Mz.trans (add_le_add zc le_rfl),cA,got⟩

/-- After a strike on an intact row, a run that is next to its cut at t is not followed
by a long wait. -/
theorem no_long_after (init : j.startBirth) {e : j.Pending} (dd : e.Record e.v w v)
    (band : j.protectedBand e.y e.a (leadIn j.s w) e.v)
    (wb : w ≤ b) (bu : b ≤ u) (ub : u ≤ b+36*j.s.high) (tail : j.clearBand e.y u e.v)
    (a1 : leadIn j.s w+j.s.high ≤ a₀) (a2 : a₀+2*j.s.high ≤ b) (clear : Clear j e.y a₀ b)
    (ua : u+j.s.high ≤ a) (run : e.interval a t k) (space : a+1344*halfRead j.s ≤ t)
    (ripe : ¬j.belowAt e.y k t) (long : t+7*length j.s ≤ e.v) : False := by
  have wide := Debit.broadWidth j
  have big := large j
  have pos := Damage.positive j.s
  have unit := Shoulder.unit j
  have half := half_large j
  have mid : j.s.Q/2 < j.s.Q := by omega
  have after := e.body (Sprout.funds j) run
  have on : k < j.s.Q := Nat.lt_of_succ_lt run.2.2.2.1
  have link := dd.linked
  have wu := wb.trans bu
  have ut : u ≤ t := (le_self_add.trans ua).trans (le_self_add.trans space)
  obtain ⟨E,El,Eh,last⟩ := linked_row link ((wu.trans ut).trans le_self_add) long
  have Ev : E ≤ e.v := El.trans long
  have dry : j.clearBand e.y u E := fun z m x l r => tail z m x l (r.trans (add_le_add_left Ev _))
  have f := Strip.soon init e band a1 a2 (fun z h => (clear z h).1)
    (fun z h k on => by have := (clear z h).2 k on; omega) bu ub dry
    (fun z h => link z ⟨h.1,h.2.trans Ev⟩) wu Ev (by
      unfold length at Eh; rify at Eh ut half pos ⊢; linarith only [Eh,ut,half,pos]) last
  obtain ⟨M,rfl⟩ : ∃ M, M = ⌊t⌋₊ := ⟨_,rfl⟩
  have Mt : ((⌊t⌋₊:ℕ):Time) ≤ t := Nat.floor_le zero_le
  have tM : t < ((⌊t⌋₊:ℕ):Time)+1 := Nat.lt_floor_add_one t
  have aM : a+j.s.high ≤ ((⌊t⌋₊:ℕ):Time) := by
    rify at space tM unit half pos ⊢; linarith only [space,tM,unit,half,pos]
  have rowM := after.rows _ ⟨le_self_add.trans aM,Mt⟩
  have oldM : j.s.U ≤ (stateRow j.r j.h e.y (⌊t⌋₊:ℕ) (j.s.Q/2)).age.val+4003*j.s.Q := by
    have step := j.body_drift (n:=1) (row_run (k:=k) after.rows after.safe on
      (le_self_add.trans aM) Mt le_rfl) (by
        rw [Nat.cast_one,one_mul]; exact tM.le.trans (add_le_add le_rfl unit))
      (fun z h => (after.before_cut on (aM.trans h.1) h.2).2)
    have level := pitch_distance (n:=j.s.Q) rowM.2.1 mid _ on (by omega) (by omega)
    unfold belowAt at ripe
    change ¬posAge j (pitch j e.y k) t+j.s.Q < j.s.U at ripe
    change posAge j (pitch j e.y k) t ≤ posAge j (pitch j e.y k) (⌊t⌋₊:ℕ)+2*1+2 at step
    change posAge j (pitch j e.y k) (⌊t⌋₊:ℕ) ≤ (stateRow j.r j.h e.y (⌊t⌋₊:ℕ) (j.s.Q/2)).age.val+_ at level
    omega
  have fM : u+60000000*j.s.high+20000000000*j.s.high ≤ ((⌊t⌋₊:ℕ):Time) := by
    rify at space ua tM unit half pos ⊢; linarith only [space,ua,tM,unit,half,pos]
  obtain ⟨A,lo,hi,rowA,heat⟩ := f.peak (a:=t) (le_self_add.trans (fM.trans Mt)) (by
    unfold length at Eh ⊢; rify at Eh half pos ⊢; linarith only [Eh,half,pos])
  have AE : A ≤ E := by
    unfold length at Eh hi; rify at Eh hi half pos ⊢; linarith only [Eh,hi,half,pos]
  obtain ⟨c,Mc,cA,got⟩ := f.renewed fM ((Mt.trans le_self_add).trans lo) AE rowM oldM
    (rowA A ⟨le_rfl,le_self_add⟩) heat (by
      unfold length at hi ⊢
      rify at hi tM unit half pos ⊢; linarith only [hi,tM,unit,half,pos])
  refine dd.no_new ?_ (cA.trans (AE.trans Ev)) got
  rify at fM Mc wu pos ⊢; linarith only [fM,Mc,wu,pos]

/-- A run with reserve left at its end is an intact row. -/
theorem clear_run {e : j.Pending} (run : e.interval (seedAt j.s w) b (j.s.Q/2)) (young : e.reserveAt b (j.s.Q/2)) :
    Clear j e.y (seedAt j.s w) b := by
  have wide := Debit.broadWidth j
  have rows := (e.body (Sprout.funds j) run).rows
  intro z date
  have row := rows z date
  refine ⟨row,fun k on => ?_⟩
  have level := pitch_distance (n:=j.s.Q/2+1) row.2.1 (by omega : j.s.Q/2 < j.s.Q) _ on
    (by omega) (by omega)
  have safe : (stateRow j.r j.h e.y z (j.s.Q/2)).age.val+j.s.Q < j.s.U := by
    rcases date.2.lt_or_eq with h|rfl
    · exact run.2.2.2.2.2 z ⟨date.1,h⟩
    unfold Stage.Pending.reserveAt at young
    omega
  omega

/-- The strike does not set the row back. -/
theorem same_period {e : j.Pending} (band : j.protectedBand e.y e.a (leadIn j.s w) e.v)
    (a1 : leadIn j.s w+j.s.high ≤ a₀) (a2 : a₀+2*j.s.high ≤ b) (clear : Clear j e.y a₀ b)
    (ba : b ≤ a) (short : a ≤ b+61000000*j.s.high) (run : e.interval a t k)
    (late : EarlyStrip.margin j a ≤ t) (tv : t ≤ e.v) :
    e.adjacentPeriods b a t (j.s.Q/2) k := by
  have wide := Debit.broadWidth j
  have pos := Damage.positive j.s
  have mid : j.s.Q/2 < j.s.Q := by omega
  have on : k < j.s.Q := Nat.lt_of_succ_lt run.2.2.2.1
  have after := e.body (Sprout.funds j) run
  have aT : a ≤ EarlyStrip.margin j a := by unfold EarlyStrip.margin; exact le_self_add
  have cost : EarlyStrip.margin j a ≤ b+30000000000*j.s.high := by
    unfold EarlyStrip.margin; rify at short pos ⊢; linarith only [short,pos]
  obtain ⟨x,pick,live⟩ := survive (k:=300000000000) (l:=900000000000) band a1 a2
    clear (ba.trans aT) cost (late.trans tv) (by unfold Stage.inside; omega)
    (by unfold Stage.inside; omega) (by omega)
  have site : x < j.s.Q := by omega
  have rowB := clear b ⟨le_self_add.trans a2,le_rfl⟩
  have rowT := after.rows _ ⟨aT,late⟩
  have one := pitch_distance (n:=j.s.Q) rowB.1.2.1 site _ mid (by omega) (by omega)
  have two := pitch_distance (n:=j.s.Q) rowT.2.1 on _ site (by omega) (by omega)
  have off := rowB.2 x site
  left
  unfold bridgeLimit
  by_cases deep : 100000000000 ≤ Phase.phase j (pitch j e.y x) b
  · have keep := keep_age (live _ ⟨ba.trans aT,le_rfl⟩).2 cost deep
    change (stateRow j.r j.h e.y b x).age.val ≤
      (stateRow j.r j.h e.y (EarlyStrip.margin j a) x).age.val+_ at keep
    omega
  change ¬_ ≤ min (stateRow j.r j.h e.y b x).age.val
    (j.s.U-(stateRow j.r j.h e.y b x).age.val) at deep
  omega

theorem spare_long (j : MachineStage g) :
    7*length j.s ≤ (spareWait j.s:Time)*j.s.high := by
  have rr : 10^40 ≤ j.s.plan.R :=
    (by decide : 10^40 ≤ Lift21.wideEnough).trans (Assembly.receiver.room g)
  have pay : 10^40*j.s.Q ≤ j.s.plan.R*j.s.Q := Nat.mul_le_mul_right j.s.Q rr
  have spare : 1000000000000000000000000000*j.s.Q ≤ spareWait j.s := by
    unfold spareWait
    norm_num at pay ⊢
    omega
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((Nat.mul_le_mul_right j.s.Q
      (by norm_num : 70000000000000000000 ≤ 1000000000000000000000000000)).trans spare)) zero_le)
  unfold length halfRead
  push_cast
  ring

/-- **The divide piece.** -/
theorem divide_paid (init : j.startBirth) {e : j.Pending} (dd : e.Record e.v w v)
    (band : j.protectedBand e.y e.a (leadIn j.s w) e.v) (cost : 3*j.s.high ≤ w)
    (early : e.roomAt w) (bu : b ≤ u) (ub : u ≤ b+36*j.s.high) (tail : j.clearBand e.y u e.v)
    (how : b = w ∨ e.After w b u) (ua : u+j.s.high ≤ a) (run : e.Restart w b a t k) :
    e.v+6*j.s.high < e.u+j.s.next.high := by
  have wide := Debit.broadWidth j
  have pos := Damage.positive j.s
  have half := half_large j
  have fund := Sprout.funds j
  have room := Assembly.receiver.room g
  have rule := seed_date cost
  have seed : leadIn j.s w+j.s.high ≤ seedAt j.s w := le_rfl
  have a2 : seedAt j.s w+2*j.s.high ≤ b := rule.le.trans run.first
  have clear : Clear j e.y (seedAt j.s w) b := by
    rcases how with rfl|h
    · intro z date
      have low := dd.settled_before cost z date
      refine ⟨low.1,fun k on => ?_⟩
      have level := pitch_distance (n:=j.s.Q/2+1) low.1.2.1 (by omega : j.s.Q/2 < j.s.Q) _ on
        (by omega) (by omega)
      have small : 4*(stateRow j.r j.h e.y z (j.s.Q/2)).age.val ≤ 3*j.s.Q := low.2
      have big := large j
      omega
    exact clear_run h.run h.young
  obtain ⟨tv,piece,space,ripe,_⟩ := run.high
  have whole : (1344*j.s.Q:Time)*j.s.high = 1344*halfRead j.s := by unfold halfRead; ring
  have space' : a+1344*halfRead j.s ≤ t := by
    refine le_trans (add_le_add le_rfl ?_) space
    rw [← whole]
    apply mul_le_mul_of_nonneg_right _ zero_le
    unfold Stage.lead
    push_cast
    exact le_add_self
  have late : EarlyStrip.margin j a ≤ t := by
    refine le_trans ?_ space'
    unfold EarlyStrip.margin
    rify at half pos ⊢; linarith only [half,pos]
  have last : e.v ≤ t+(spareWait j.s:Time)*j.s.high := by
    by_contra! long
    exact no_long_after init dd band run.first bu ub tail seed a2 clear ua piece space' ripe
      ((add_le_add le_rfl (spare_long j)).trans long.le)
  have reach : a ≤ b+(bridgeLimit j.s:Time)*j.s.high := by
    rw [bridge_eq]
    refine run.short.trans (add_le_add le_rfl ?_)
    rify at half pos ⊢; linarith only [half,pos]
  have open' : w+62000000*j.s.high ≤ e.u+(bridgeLimit j.s:Time)*j.s.high := early
  rcases how with rfl|h
  · refine run_pays fund room (le_trans ?_ open') piece last
    refine run.short.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) zero_le))
  refine pair_pays fund room ?_ h.run piece run.back reach late
    (same_period band seed a2 clear run.back run.short piece late tv) last
  exact (le_self_add.trans rule.le).trans (le_self_add.trans open')

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust

#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.no_long_after
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.same_period
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.divide_paid
