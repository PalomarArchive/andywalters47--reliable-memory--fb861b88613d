module

public import Wait.Opens
public import Wait.Short

/-! CLAUDE_1, 22 December 2026. §16.4 → §17.5. A long wait after a late strike on an intact
row. The row reaches a hot date soon after the strike. It got there on the young side, so a
new row was captured after w, against the record. -/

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
variable {g : Goal} {j : MachineStage g} {o : ℤ} {a₀ a b t u v w d E A T : Time} {o' : Time}
    {i k n m N M X K : ℕ}

/-- Low somewhere at N, or cold later: still low at the hot date A. -/
theorem Strip.low_end (f : Strip j o d w E) (early : w+20000000000*j.s.high ≤ (N:Time))
    (NA : (N:Time) ≤ A) (done : A ≤ E) (warm : fullHeat j o A)
    (span : A ≤ (N:Time)+(K:Time)*Pace.block j) (big : j.s.Q+8000000 ≤ X)
    (some : fullHeat j o N → (∀ t ∈ Set.Icc (N:Time) A, fullHeat j o t) →
      ∃ i, Dusk.Bulk j.s i ∧ posAge j (pitch j o i) N ≤ X) :
    ∃ i, Dusk.Bulk j.s i ∧ posAge j (pitch j o i) A ≤ X+K*1000000 := by
  by_cases all : ∀ t ∈ Set.Icc (N:Time) A, fullHeat j o t
  · obtain ⟨i,inside,low⟩ := some (all N ⟨le_rfl,NA⟩) all
    have up := (f.climb early inside K NA done (fun t h => all t ⟨h.1,h.2.le⟩ i inside)
      (all N ⟨le_rfl,NA⟩ i inside) span).2.2
    exact ⟨i,inside,up.trans (Nat.add_le_add_right low _)⟩
  obtain ⟨m,Nm,mA,cold⟩ := first_cold warm all
  have Nm' : (N:Time) ≤ m := Nat.cast_le.mpr Nm
  obtain ⟨c,i,mc,cA,inside,low,hot⟩ :=
    f.enter (early.trans Nm') (by rwa [Nat.ceil_natCast]) mA done warm
  have up := (f.climb (early.trans (Nm'.trans mc)) inside K cA done
    (fun t h => hot t ⟨h.1,h.2.le⟩ i inside) (hot c ⟨le_rfl,cA⟩ i inside)
    (span.trans (add_le_add_left (Nm'.trans mc) _))).2.2
  exact ⟨i,inside,by omega⟩

/-- A hot full row with one low site is far from its cut on the young side. -/
theorem far_low (row : cohort j.r j.h o A) (heat : hot j o A) (inside : Dusk.Bulk j.s i)
    (low : posAge j (pitch j o i) A+2000000000000*j.s.Q ≤ j.s.U) : Far j o A := by
  have wide := Debit.broadWidth j
  have warm : fullHeat j o A := fun k ink =>
    ⟨Sprout.stamped row (bulk ink).site,by have := heat k (bulk ink).site; omega⟩
  have mem := one_period row warm
  intro k ink
  have two := pitch_distance (n:=j.s.Q) mem.2.1 (bulk ink).site _ (bulk inside).site
    (by have := (bulk ink).site; omega) (by have := (bulk inside).site; omega)
  have one := pitch_distance (n:=j.s.Q) mem.2.1 (bulk inside).site _ (bulk ink).site
    (by have := (bulk inside).site; omega) (by have := (bulk ink).site; omega)
  refine ⟨Sprout.stamped row (bulk ink).site,heat k (bulk ink).site,?_⟩
  change posAge j (pitch j o k) A ≤ posAge j (pitch j o i) A+_ at one
  omega

/-- An old row, whole up to b: still next to its cut at b, or already low somewhere. -/
theorem Strip.sides (f : Strip j o d w b) (early : w+20000000000*j.s.high ≤ (M:Time))
    (Mb : (M:Time) ≤ b) (row : members j.r j.h o M) (last : members j.r j.h o b)
    (old : j.s.U ≤ (stateRow j.r j.h o M (j.s.Q/2)).age.val+4003*j.s.Q)
    (span : b ≤ (M:Time)+(K:Time)*Pace.block j) :
    j.s.U ≤ (stateRow j.r j.h o b (j.s.Q/2)).age.val+5000*j.s.Q ∨
    ∃ i, Dusk.Bulk j.s i ∧ posAge j (pitch j o i) b ≤ j.s.Q+8000000+K*1000000 := by
  have wide := Debit.broadWidth j
  have mid : j.s.Q/2 < j.s.Q := by omega
  by_cases warm : fullHeat j o b
  · by_cases all : ∀ t ∈ Set.Icc (M:Time) b, fullHeat j o t
    · have ink : Dusk.Bulk j.s 1000 := by unfold Dusk.Bulk; omega
      have site := (bulk ink).site
      have up := f.rises early Mb le_rfl all ink
      have one := pitch_distance (n:=j.s.Q/2+1) row.2.1 site _ mid (by omega) (by omega)
      have two := pitch_distance (n:=j.s.Q/2+1) last.2.1 mid _ site (by omega) (by omega)
      change (stateRow j.r j.h o M 1000).age.val ≤ (stateRow j.r j.h o b 1000).age.val at up
      left; omega
    exact .inr (f.low_end early Mb le_rfl warm span le_rfl fun _ h => (all h).elim)
  unfold fullHeat at warm
  push Not at warm
  obtain ⟨i,inside,lost⟩ := warm
  have site := (bulk inside).site
  have low : ¬j.s.Q ≤ 8*Phase.phase j (pitch j o i) b := fun h => lost ⟨Sprout.stamped last.cohort site,h⟩
  change ¬j.s.Q ≤ 8*min (stateRow j.r j.h o b i).age.val (j.s.U-(stateRow j.r j.h o b i).age.val) at low
  have two := pitch_distance (n:=j.s.Q/2+1) last.2.1 mid _ site (by omega) (by omega)
  have cap : (stateRow j.r j.h o b i).age.val < j.s.U := Fin.isLt _
  by_cases young : 8*(stateRow j.r j.h o b i).age.val < j.s.Q
  · exact .inr ⟨i,inside,by change (stateRow j.r j.h o b i).age.val ≤ _; omega⟩
  left; omega

/-- The upper half of `keep_age`. -/
theorem keep_low (run : MemberRun j.A (pitch j o i) b T) (span : T ≤ b+30000000000*j.s.high)
    (deep : 100000000000 ≤ Phase.phase j (pitch j o i) b) :
    posAge j (pitch j o i) T ≤ posAge j (pitch j o i) b+60000000002 := by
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
      have b1 : (p n).val < j.s.U := (p n).isLt
      have b2 : (p (n+1)).val < j.s.U := (p (n+1)).isLt
      rcases next with h|h|h
      · omega
      · omega
      exfalso
      have low := Phase.charge (m:=p (n+1)) (n:=p n) turned
      change min (p n).val (j.s.U-(p n).val) ≤ min (p (n+1)).val (j.s.U-(p (n+1)).val)+1 at low
      omega
  have fin := (back grid.n le_rfl).2
  simp only [p,grid.first,grid.last] at fin
  change (j.A.F (j.h (pitch j o i) T)).age.val ≤ (j.A.F (j.h (pitch j o i) b)).age.val+_
  omega

/-- After the strike, a hot date that comes soon is on the young side. -/
theorem Across.low_after {e : j.Pending} (f : Across j e.y e.a e.v o' a b d w E N)
    (side : j.s.U ≤ (stateRow j.r j.h e.y b (j.s.Q/2)).age.val+5000*j.s.Q ∨
      ∃ i, Dusk.Bulk j.s i ∧ posAge j (pitch j e.y i) b ≤ 80000000000*j.s.Q)
    (NA : (N:Time) ≤ A) (done : A ≤ E) (row : cohort j.r j.h e.y A) (heat : hot j e.y A)
    (span : A ≤ (N:Time)+(K:Time)*Pace.block j) :
    ∃ i, Dusk.Bulk j.s i ∧ posAge j (pitch j e.y i) A ≤ 90000000000*j.s.Q+K*1000000 := by
  have wide := Debit.broadWidth j
  have big := large j
  have warm : fullHeat j e.y A := fun k ink =>
    ⟨Sprout.stamped row (bulk ink).site,by have := heat k (bulk ink).site; omega⟩
  have mid : j.s.Q/2 < j.s.Q := by omega
  have rowB := f.rows b ⟨le_self_add.trans f.before,le_rfl⟩
  have bN : b ≤ (N:Time) := f.bw.trans (le_self_add.trans f.start)
  obtain ⟨k,pick,live⟩ := survive (k:=300000000000) (l:=900000000000) f.band f.oa f.before
    f.rows bN f.cost f.tv (by unfold Stage.inside; omega) (by unfold Stage.inside; omega) (by omega)
  have inside : Dusk.Bulk j.s k := by unfold Dusk.Bulk; omega
  have site := (bulk inside).site
  have off := rowB.2 k site
  have run := (live N ⟨bN,le_rfl⟩).2
  refine f.toStrip.low_end f.early NA done warm span (by omega) fun hotN all => ⟨k,inside,?_⟩
  have near := (f.same inside le_self_add le_rfl (hotN k inside).1).1
  have here := (hotN k inside).2
  have deep : 100000000000 ≤ Phase.phase j (pitch j e.y k) b := by omega
  rcases side with old|⟨i,ini,low⟩
  · exfalso
    have flat := pitch_distance (n:=j.s.Q/2+1) rowB.1.2.1 site _ mid (by omega) (by omega)
    have keep := keep_age run f.cost deep
    have up := f.toStrip.rises f.early NA done all inside
    have top := heat k site
    change _ ≤ min (posAge j (pitch j e.y k) A) (j.s.U-posAge j (pitch j e.y k) A) at top
    change (stateRow j.r j.h e.y b k).age.val ≤ _ at keep
    omega
  have keep := keep_low run f.cost deep
  have flat := pitch_distance (n:=j.s.Q) rowB.1.2.1 (bulk ini).site _ site
    (by have := (bulk ini).site; omega) (by omega)
  change _ ≤ (stateRow j.r j.h e.y b k).age.val+_ at keep
  change (stateRow j.r j.h e.y b i).age.val ≤ _ at low
  omega

/-- **A late strike on an intact row is not followed by a long wait.** -/
theorem no_long (init : j.startBirth) {e : j.Pending} (dd : e.Record e.v w v)
    (band : j.protectedBand e.y e.a (leadIn j.s w) e.v) (cost : 3*j.s.high ≤ w)
    (n : e.NearCut w t b u)
    (a1 : leadIn j.s w+j.s.high ≤ a₀) (a2 : a₀+2*j.s.high ≤ b) (clear : Clear j e.y a₀ b)
    (long : u+7*length j.s ≤ e.v) : False := by
  have wide := Debit.broadWidth j
  have big := large j
  have pos := Damage.positive j.s
  have unit := Shoulder.unit j
  have half : 100000000000000000000000000000000*j.s.high ≤ halfRead j.s := by
    unfold halfRead
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast wide) zero_le
  have next := Stage.passage_room j.s (Assembly.receiver.room g)
  have mid : j.s.Q/2 < j.s.Q := by omega
  have fund := Sprout.funds j
  have lead : leadIn j.s w+3*j.s.high = w := tsub_add_cancel_of_le cost
  have seed : seedAt j.s w = leadIn j.s w+j.s.high := rfl
  have wt : w ≤ t := n.prefixRow.2.1.1
  have tb : t ≤ b := n.prefixRow.1
  have bu := n.jump
  have ub := n.close
  have old := e.body fund n.prefixRow.2.1.2
  have risk := n.risk
  unfold Stage.Pending.reserveAt at risk
  have sw : seedAt j.s w ≤ w := by
    rw [seed]; rify at lead pos ⊢; linarith only [lead,pos]
  have sw' : seedAt j.s w+j.s.high ≤ w := by
    rw [seed]; rify at lead pos ⊢; linarith only [lead,pos]
  have step (x : Time) (m : ℕ) (wx : w ≤ x) (xt : x ≤ t) (short : t ≤ x+(m:Time)*j.s.high) :
      (stateRow j.r j.h e.y t (j.s.Q/2)).age.val ≤
        (stateRow j.r j.h e.y x (j.s.Q/2)).age.val+2*m+2 := by
    exact j.body_drift (row_run (k:=j.s.Q/2) old.rows old.safe mid (sw.trans wx) xt le_rfl) short
      (fun z h => (old.before_cut mid (sw'.trans (wx.trans h.1)) h.2).2)
  have low : 4*(stateRow j.r j.h e.y w (j.s.Q/2)).age.val ≤ 3*j.s.Q :=
    (dd.word.1.1.2.1 w le_rfl le_self_add).2
  have far : w+halfRead j.s < t := by
    by_contra! near
    have := step w j.s.Q le_rfl wt near
    omega
  obtain ⟨M,rfl⟩ : ∃ M, M = ⌊t⌋₊ := ⟨_,rfl⟩
  have Mt : ((⌊t⌋₊:ℕ):Time) ≤ t := Nat.floor_le zero_le
  have tM : t < ((⌊t⌋₊:ℕ):Time)+1 := Nat.lt_floor_add_one t
  have wM : w+57040*j.s.high+20000000000*j.s.high ≤ ((⌊t⌋₊:ℕ):Time) := by
    rify at far tM unit half pos ⊢; linarith only [far,tM,unit,half,pos]
  have wM' : w ≤ ((⌊t⌋₊:ℕ):Time) := le_self_add.trans (le_self_add.trans wM)
  have rowM := old.rows _ ⟨sw.trans wM',Mt⟩
  have oldM : j.s.U ≤ (stateRow j.r j.h e.y (⌊t⌋₊:ℕ) (j.s.Q/2)).age.val+4003*j.s.Q := by
    have := step _ 1 wM' Mt (by
      rw [Nat.cast_one,one_mul]; exact tM.le.trans (add_le_add le_rfl unit))
    omega
  have link := dd.linked
  have bv : b ≤ e.v := bu.trans (le_self_add.trans long)
  have bodyB := (clear b ⟨le_self_add.trans a2,le_rfl⟩).1
  have lookEarly : leadIn j.s w+12*j.s.high ≤ w+9*j.s.high := by
    rify at lead ⊢; linarith only [lead]
  have g₀ := Strip.start init n.clear lookEarly
    (old.rows (w+9*j.s.high) ⟨sw.trans le_self_add,by
      rify at far half pos ⊢; linarith only [far,half,pos]⟩).cohort link le_self_add bv bodyB.cohort
  have wu := wt.trans (tb.trans bu)
  obtain ⟨E,El,Eh,last⟩ := linked_row link (wu.trans le_self_add) long
  have Ev : E ≤ e.v := El.trans long
  have dry : j.clearBand e.y u E := fun z m x l r => n.tail z m x l (r.trans (add_le_add_left Ev _))
  have f := Strip.soon init e band a1 a2 (fun z h => (clear z h).1)
    (fun z h k on => by have := (clear z h).2 k on; omega) bu ub dry
    (fun z h => link z ⟨h.1,h.2.trans Ev⟩) wu Ev (by
      unfold length at Eh; rify at Eh half pos ⊢; linarith only [Eh,half,pos]) last
  obtain ⟨A,lo,hi,rowA,heat⟩ := f.peak le_rfl (by
    unfold length at Eh ⊢; rify at Eh half pos ⊢; linarith only [Eh,half,pos])
  have AE : A ≤ E := by
    unfold length at Eh hi; rify at Eh hi half pos ⊢; linarith only [Eh,hi,half,pos]
  obtain ⟨N,rfl⟩ : ∃ N, N = ⌈u+60000000*j.s.high+25000000000*j.s.high⌉₊ := ⟨_,rfl⟩
  have Nlo := Nat.le_ceil (u+60000000*j.s.high+25000000000*j.s.high)
  have Nhi := Nat.ceil_lt_add_one (a:=u+60000000*j.s.high+25000000000*j.s.high) zero_le
  have NA : ((⌈u+60000000*j.s.high+25000000000*j.s.high⌉₊:ℕ):Time)+100000000000000000*j.s.high ≤ A := by
    rify at Nhi lo half unit pos ⊢; linarith only [Nhi,lo,half,unit,pos]
  have NE := (le_self_add.trans NA).trans AE
  have both : Across j e.y e.a e.v (leadIn j.s w) a₀ b u (u+60000000*j.s.high) E
      ⌈u+60000000*j.s.high+25000000000*j.s.high⌉₊ :=
    ⟨f,band,a1,a2,clear,bu.trans le_self_add,Nlo,by
      rify at Nhi ub unit pos ⊢; linarith only [Nhi,ub,unit,pos],NE,NE.trans Ev⟩
  have reach := n.prefixRow.2.2.1.limit
  rw [bridge_eq] at reach
  have early : leadIn j.s w+57040*j.s.high+20000000000*j.s.high ≤ ((⌊t⌋₊:ℕ):Time) := by
    rify at wM lead pos ⊢; linarith only [wM,lead,pos]
  have early' : w+9*j.s.high+57031*j.s.high+20000000000*j.s.high ≤ ((⌊t⌋₊:ℕ):Time) := by
    rify at wM ⊢; linarith only [wM]
  have side := g₀.sides (K:=77000*j.s.Q) early' (Mt.trans tb) rowM bodyB oldM (by
    unfold Pace.block
    unfold halfRead at reach half
    push_cast
    rify at reach tM unit half pos ⊢; linarith only [reach,tM,unit,half,pos])
  obtain ⟨i,inside,small⟩ := both.low_after (K:=3000000000000000000*j.s.Q)
    (side.imp_right fun ⟨i,ink,h⟩ => ⟨i,ink,by omega⟩) (le_self_add.trans NA) AE
    (rowA A ⟨le_rfl,le_self_add⟩) heat (by
      unfold length at hi
      unfold Pace.block
      unfold halfRead at hi half
      push_cast
      rify at hi Nlo unit half pos ⊢; linarith only [hi,Nlo,unit,half,pos])
  have good := far_low (rowA A ⟨le_rfl,le_self_add⟩) heat inside (by omega)
  obtain ⟨c,Mc,cA,got⟩ := both.captured g₀ early' (Mt.trans tb) rowM oldM NA AE good (by
    unfold length at hi
    rify at hi next ub reach tM half unit pos ⊢
    linarith only [hi,next,ub,reach,tM,half,unit,pos])
  refine dd.no_new ?_ (cA.trans (AE.trans Ev)) got
  rify at wM Mc pos ⊢; linarith only [wM,Mc,pos]

/-- **The late-strike piece on an intact row.** Short waits are paid, long ones do not occur. -/
theorem intact_paid (init : j.startBirth) {e : j.Pending} (dd : e.Record e.v w v)
    (band : j.protectedBand e.y e.a (leadIn j.s w) e.v) (cost : 3*j.s.high ≤ w)
    (early : e.roomAt w) (n : e.NearCut w t b u)
    (a1 : leadIn j.s w+j.s.high ≤ a₀) (a2 : a₀+2*j.s.high ≤ b) (clear : Clear j e.y a₀ b) :
    e.v+6*j.s.high < e.u+j.s.next.high := by
  apply n.short (Sprout.funds j) (Assembly.receiver.room g) cost early
  by_contra! long
  refine no_long init dd band cost n a1 a2 clear (le_trans ?_ long.le)
  have rr : 10^40 ≤ j.s.plan.R :=
    (by decide : 10^40 ≤ Lift21.wideEnough).trans (Assembly.receiver.room g)
  have pay : 10^40*j.s.Q ≤ j.s.plan.R*j.s.Q := Nat.mul_le_mul_right j.s.Q rr
  have spare : 1000000000000000000000000000000*j.s.Q ≤ spareWait j.s := by
    unfold spareWait
    norm_num at pay ⊢
    omega
  have spare' : (1000000000000000000000000000000*j.s.Q:Time)*j.s.high ≤
      (spareWait j.s:Time)*j.s.high := mul_le_mul_of_nonneg_right (by exact_mod_cast spare) zero_le
  have reach := n.prefixRow.2.2.1.limit
  rw [bridge_eq] at reach
  have close := n.close
  have wide := Debit.broadWidth j
  have pos := Damage.positive j.s
  have half : 100000000000000000000000000000000*j.s.high ≤ halfRead j.s := by
    unfold halfRead
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast wide) zero_le
  unfold length
  unfold halfRead at reach half ⊢
  rify at spare' reach close half pos ⊢
  linarith only [spare',reach,close,half,pos]

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust

#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.Across.low_after
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.no_long
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.intact_paid
