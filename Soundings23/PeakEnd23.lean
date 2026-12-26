module

public import Estuary23.Result
public import Passage22.Crown
public import Passage22.Candidate

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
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
variable {g : Goal} {j : MachineStage g} {o x X y : ℤ} {a b t v u w h r p q z c l d s E : Time}
    {i k n m : ℕ} {e : j.New}


/-- The actual last row before U−6Q lies well inside this range. -/
def Sunset (j : MachineStage g) (o : ℤ) (a : Time) :=
  ∀ i < j.s.Q, j.s.U ≤ (stateRow j.r j.h o a i).age.val + 5002*j.s.Q ∧
    (stateRow j.r j.h o a i).age.val+20000000002 < j.s.U

theorem Sunset.warm (r : Sunset j o a) (i : ℕ) (on : i < j.s.Q) :
    20000000002 < Phase.phase j (pitch j o i) a := by
  have h := r i on
  have sz := stockWidth j
  have room := vastEnd j.s (Assembly.receiver.room g)
  change 20000000002 < min (stateRow j.r j.h o a i).age.val (j.s.U-(stateRow j.r j.h o a i).age.val)
  omega

theorem Sunset.right (r : Sunset j o a) (i : ℕ) (on : i < j.s.Q) :
    newRange j.s + 150002 < (stateRow j.r j.h o a i).age.val := by
  have h := r i on
  have sz := stockWidth j
  have room := vastEnd j.s (Assembly.receiver.room g)
  unfold newRange
  omega

theorem Sunset.no_low (sun : Sunset j o a) (strip : j.Intact o a b) (ab : a ≤ b)
    (pre : ∀ t ∈ Set.Icc a b, ∀ i < j.s.Q, (stateRow j.r j.h o t i).age.val < j.s.U-1) 
    (i : ℕ) (on : i < j.s.Q) : newRange j.s < (stateRow j.r j.h o b i).age.val := by
    let x := Nineteen.place j.s o i
    let P (s : j.L.S) := newRange j.s < (j.r.state s).age.val
    have initial : P (j.h x a) := lt_trans (lt_add_of_pos_right _ (by decide : 0 < 150002)) (sun.right i on)
    by_contra bad
    obtain ⟨v,av,vb,sw,off,ok⟩ := Seventeen.firstExit
      j.ground.regular.right j.ground.regular.finite ab initial bad
    have z : (stateRow j.r j.h o v i).age.val ≤ newRange j.s := le_of_not_gt off
    have late : EarlyStrip.margin j a < v := by
      by_contra! early
      have run : MemberRun j.A x a v :=
        ⟨j.ground,av.le,fun t h => ((strip.held t ⟨h.1,h.2.trans vb⟩).2 i on).2,
          fun _ h => strip.safe i on _ ⟨h.1,h.2.trans vb⟩⟩
      have span : v ≤ a+100000*j.s.high := early.trans (add_le_add_right
        (mul_le_mul_of_nonneg_right (by norm_num : (2820:Time) ≤ 100000) zero_le) _)
      have back := (Stage.Chain.drift run (fun u h => by
        rw [on_still rfl]
        exact pre _ ⟨h.1,h.2.trans vb⟩ i on) span).1
      change (stateRow j.r j.h o a i).age.val ≤ (stateRow j.r j.h o v i).age.val+150002 at back
      have st := sun.right i on
      omega
    obtain ⟨w,stamp,next,_⟩ := Thirteen.prior j.ground.regular.finite
      (zero_le.trans_lt av) sw
    have now := j.cohort_resident (strip.held v ⟨av.le,vb⟩) on
    have deep := EarlyStrip.deep late
    obtain ⟨here,lag,paid⟩ := j.late_prior strip.dry deep vb now next
    obtain ⟨_,guard⟩ := j.clear_view strip.dry _ _ deep vb now v le_rfl
      (lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered))
    obtain ⟨u,wu,uv,_,_,hit⟩ := observation j.ground.tests j.ground.regular.right
      j.ground.regular.finite stamp next here guard
    have early : u < v := (lt_add_of_pos_right _ (by
      have := j.M.P.pos; positivity : 0 < j.M.P.lower/4)).trans_le uv
    have h : w ∈ Set.Ico a b := ⟨le_self_add.trans paid.le,next.1.trans_le vb⟩
    have old := j.cohort_resident (strip.held w ⟨h.1,h.2.le⟩) on
    have cold := j.cohort_cold strip.dry strip.safe strip.held (EarlyStrip.old late lag) h.2.le old
    have head := (j.data_eq (throughout j.ground.regular.right next wu.le early) 0).1
    have valid : eligible (headAt j.r j.h ⟨x,u⟩)
        (noSplitWait (Control.cells (j.inputAt x u))) := by
      rw [head]
      exact ⟨old.1,cold,.inl (Nat.zero_le _ |>.trans_lt (ok w h.1 next.1)),pre w ⟨h.1,h.2.le⟩ i on,.inr ((strip.held w ⟨h.1,h.2.le⟩).2 i on).2⟩
    obtain ⟨_,_,step⟩ := j.running_step 0 (j.physical _ _ _ hit) valid now
    have pos : newRange j.s < (headAt j.r j.h ⟨x,w⟩).age.val := ok w h.1 next.1
    change (headAt j.r j.h ⟨x,v⟩).age.val ≤ newRange j.s at z
    rcases step with ⟨h₁,_⟩|⟨h₁,_⟩|⟨h₁,_⟩ <;>
      simp only [Twenty.age,zero_mul,add_zero,head] at h₁ <;> omega

theorem firstEdge (ab : a ≤ b) (heat : Sunset j o a)
    (on : i < j.s.Q) (top : (stateRow j.r j.h o b i).age.val = j.s.U-1) :
    ∃ p, a < p ∧ p ≤ b ∧ (∀ r ∈ Set.Ico a p, ∀ k < j.s.Q,
      (stateRow j.r j.h o r k).age.val < j.s.U-1) ∧
      ∃ k < j.s.Q, switch j.h (pitch j o k) p ∧
        (stateRow j.r j.h o p k).age.val = j.s.U-1 := by
  let P (n : ℕ) := a < (n:Time) ∧ ∃ k < j.s.Q, switch j.h (pitch j o k) (n:Time) ∧
    (stateRow j.r j.h o (n:Time) k).age.val = j.s.U-1
  have hit (r : Time) (lo : a ≤ r) (k : ℕ) (site : k < j.s.Q)
      (endAt : ¬(stateRow j.r j.h o r k).age.val < j.s.U-1) : ∃ n, P n ∧ (n:Time) ≤ r := by
    let R (y : j.L.S) := (j.r.state y).age.val < j.s.U-1
    have first : R (j.h (pitch j o k) a) := by
      have margin := (heat k site).2
      change (stateRow j.r j.h o a k).age.val < j.s.U-1
      omega
    obtain ⟨p,ap,pr,sw,off,_⟩ := Seventeen.firstExit
      j.ground.regular.right j.ground.regular.finite lo first endAt
    obtain ⟨n,rfl⟩ := switches_integer j.gridline sw
    have bound : (stateRow j.r j.h o (n:Time) k).age.val < j.s.U := Fin.isLt _
    change ¬ (stateRow j.r j.h o (n:Time) k).age.val < j.s.U-1 at off
    exact ⟨n,⟨ap,k,site,sw,by omega⟩,pr⟩
  obtain ⟨n,ok,last⟩ := hit b ab i on top.not_lt
  have some : ∃ n, P n := ⟨n,ok⟩
  have good := Nat.find_spec some
  refine ⟨Nat.find some,good.1,(Nat.cast_le.mpr (Nat.find_min' some ok)).trans last,?_,good.2⟩
  intro r bounds k site
  by_contra bad
  obtain ⟨m,start,date⟩ := hit r bounds.1 k site bad
  exact (date.trans_lt bounds.2).not_ge (Nat.cast_le.mpr (Nat.find_min' some start))


/-- Even if every pitch stays occupied, the last part of the period
has a physical switch at the terminal age. -/
theorem Strip.findEdge (f : Strip j o d w t) (wa : w ≤ a) (endAt : b ≤ t)
    (heat : Sunset j o a)
    (launch : launchRow j o a)
    (date : b = clockDate j.s a (sweepCost j.s+4)) :
    ∃ r ∈ Set.Icc a b, (∀ v ∈ Set.Icc a r, cohort j.r j.h o v) ∧
      ∃ k < j.s.Q, (stateRow j.r j.h o r k).age.val = j.s.U-1 := by
  by_cases lose : Phase.HoldTest.departure j o a b
  · obtain ⟨v,_,vb,held,i,on,r,ar,_,read,_,_,top,_⟩ := lose
    exact ⟨r,⟨le_self_add.trans ar.le,read.before.le.trans vb⟩,
      fun u h => held u ⟨h.1,h.2.trans_lt read.before⟩,i,on,top.1⟩
  have strip := f.intact wa endAt launch lose
  have h : ∃ r ∈ Set.Icc a b, ∃ k < j.s.Q, (stateRow j.r j.h o r k).age.val = j.s.U-1 := by
    have z : 0 < j.s.Q := lt_of_lt_of_le (by decide) (stockWidth j)
    by_contra! no
    have pre (v : Time) (hv : v ∈ Set.Icc a b) (i : ℕ) (hi : i < j.s.Q) :
        (stateRow j.r j.h o v i).age.val < j.s.U-1 := by
      have young := no v hv i hi
      have lt : (stateRow j.r j.h o v i).age.val < j.s.U := Fin.isLt _
      omega
    have ab : a ≤ b := by rw [date];exact le_self_add
    have later := heat.no_low strip ab pre 0 z
    have small := j.swept (Sprout.funds j) strip (fun i on => .inr (heat i on).1)
      le_rfl (by rw [date,←clockDate_add]; have := Damage.positive j.s; exact lt_add_of_pos_right _ (by positivity))
      (by rw [date];exact clockDate_mono _ _ (by omega)) z
    exact small.not_ge later.le
  obtain ⟨r,hr,k,hk,v⟩ := h
  exact ⟨r,hr,fun u h => strip.held u ⟨h.1,h.2.trans hr.2⟩,k,hk,v⟩

theorem Strip.sunStamp (f : Strip j o d w t)
    (warm : w+20000000000*j.s.high ≤ a)
    (heat : Sunset j o a) (launch : launchRow j o a)
    (space : a+5*length j.s ≤ t) :
    ∃ c, w < c ∧ c < t ∧ captures j.r j.h o c := by
  have pos := Damage.positive j.s
  let b := clockDate j.s a (sweepCost j.s+4)
  have short : b ≤ a+length j.s := by
    unfold b clockDate length halfRead
    rw [←mul_assoc (10000000000000000000:Time)]
    have bound : sweepCost j.s+4 ≤ 10000000000000000000*j.s.Q := by
      have := stockWidth j
      unfold sweepCost splitSpan
      omega
    refine add_le_add_right (mul_le_mul_of_nonneg_right ?_ zero_le) _
    exact_mod_cast bound
  have tail : b+4*length j.s ≤ t := by
    apply le_trans _ space
    rw [show (5:Time)=1+4 by norm_num,add_mul,one_mul,← add_assoc]
    exact add_le_add_left short _
  obtain ⟨r,⟨ar,rb⟩,held,i,on,top⟩ := f.findEdge (le_self_add.trans warm)
    (le_self_add.trans tail) heat launch rfl
  obtain ⟨p,ap,pr,before,k,site,sw,age⟩ := firstEdge ar heat on top
  have pt : p ≤ t := pr.trans (rb.trans (le_self_add.trans tail))
  have wa : w ≤ a := le_self_add.trans warm
  have strip : j.Intact o a p :=
    ⟨f.subdry wa pt,Break.pitch_guard f.dry (f.warm.trans wa) pt,
      fun v hv => held _ ⟨hv.1,hv.2.trans pr⟩⟩
  have full := Crown.crown strip ap.le heat.warm before
  obtain ⟨high,cold⟩ := anchor_cold full site age
  have clear := (f.reserve (warm.trans ap.le) pt).unhurt_before
    (lt_add_of_pos_right _ pos) le_rfl
  have entry : candidate j.r j.h o p :=
    ⟨⟨k,site,sw⟩,clear,strip.held p ⟨ap.le,le_rfl⟩⟩
  have later := (add_le_add_left (pr.trans rb) (4*length j.s)).trans tail
  obtain ⟨v,pv,late,cand,patient⟩ := f.settle (warm.trans ap.le) later entry cold
  have pos := Thrust.positive j
  have big := Stage.passage_room j.s (Assembly.receiver.room g)
  have room : v ≤ p+j.s.next.high := by
    unfold length at late
    rify at late big pos ⊢
    linarith only [late,big,pos]
  have stop : v < t := by
    unfold length at late later
    rify at late later pos ⊢
    linarith only [late,later,pos]
  obtain ⟨c,pc,cv,stamp,_⟩ := Nineteen.first_packet j.gridline entry (.inr ⟨full,high⟩) pv room cand patient
  exact ⟨c,(wa.trans_lt ap).trans_le pc,cv.trans_lt stop,stamp⟩
