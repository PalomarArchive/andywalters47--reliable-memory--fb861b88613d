module

public import Ports.Rise
public import Wait.Held
public import Wait.Closed

/-! CLAUDE_1, 24 December 2026. §§17.5, 19.5. The end of a period with one strike nearby: the next word is captured
before any later date at which the row is whole and well past its cut. -/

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
variable {g : Goal} {j : MachineStage g} {o x X y : ℤ} {a b c d e h l m o' p q r s t u v w z E A T : Time} {i k n M N : ℕ}

/-- `Strip.hit` for a row that lives on: no captures are needed. -/
theorem Strip.hit_to (init : j.startBirth) (band : j.protectedBand oY oA o' oV)
    (hit : j.strike oY o' oV X s) (row : cohort j.r j.h oY z) (first : o'+4*j.s.high ≤ z)
    (zu : z ≤ u) (near : u ≤ z+9000000*halfRead j.s) (dry : j.clearBand oY u E) (Ev : E ≤ oV)
    (owner : LastOwner (g:=g) j oY x b E) (bu : b ≤ u) (last : cohort j.r j.h oY E) :
    Strip j oY u (u+200000*j.s.high) E := by
  have pos := Damage.positive j.s
  have wide := Span.wide j
  refine ⟨init,dry,add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) zero_le),?_,last⟩
  obtain ⟨l,ll⟩ := exists_add_of_le (show 2*j.s.high ≤ z by
    rify at first pos ⊢; linarith only [first,pos,NNReal.coe_nonneg o'])
  rw [add_comm] at ll
  have base : o'+2*j.s.high ≤ l := by rify at first ll ⊢; linarith only [first,ll]
  intro v date y home old
  rcases le_total (u+10*j.s.high+1202*halfRead j.s) v with h|h
  · exact Blackout.noLate last owner dry (m:=15000000*j.s.Q) (by omega)
      ((add_le_add_left (bu.trans le_self_add) _).trans h) h date.2 date.2 home old
  refine wide_no_stock (checked_from dry) (hit_columns band hit base Ev)
    (le_add_self.trans base) ll.symm zu ?_ row date.1 date.2 ?_ ⟨home,old⟩
  · unfold reachSpan
    rw [mul_assoc]
    change _ ≤ z+10000000*halfRead j.s
    rify at near wide pos ⊢; linarith only [near,wide,pos]
  unfold traceEnd
  rify at h wide pos ⊢; linarith only [h,wide,pos]

/-- `settled_or_old` for an owner much older than the strike. -/
theorem settled_since (init : j.startBirth) {z : ℤ} (off : ∀ y t, j.strike o a T y t → |y-z| ≤ 15*(j.s.B:ℤ))
    (before : j.clearBand o a p) (post : j.clearBand o d T) (pd : p ≤ d) (dp : d ≤ p+36*j.s.high)
    (room : a+100000000000000*j.s.high ≤ p) (owner : LastOwner (g:=g) j o x b T) (bd : b ≤ d)
    (row : cohort j.r j.h o T) (far : Far j o T) (long : d+12000000000*halfRead j.s ≤ T) :
    (∃ v, d ≤ v ∧ v ≤ T ∧ candidate j.r j.h o v ∧ patient j.r j.h o v) ∨
    ∃ m, m+90000000000000*j.s.high = p ∧ Spent (g:=g) j o (m+1) p ∧
      Spent (g:=g) j o (d+3100000000*j.s.high+1) T := by
  have pos := Damage.positive j.s
  obtain ⟨one,half,_⟩ := sizes j
  let S := d+3100000000*j.s.high
  rcases last_stock (g:=g) (j:=j) (s:=S) (E:=T) o with quiet|⟨q,n,on,Sq,qT,base,old,quiet⟩
  · obtain ⟨m,eq⟩ := exists_add_of_le (show 90000000000000*j.s.high ≤ p by
      rify at room pos ⊢; linarith only [room,pos,NNReal.coe_nonneg a])
    rw [add_comm] at eq
    rcases last_stock (g:=g) (j:=j) (s:=m) (E:=p) o with quiet'|⟨q,n,on,mq,qp,base,old,_⟩
    · exact .inr ⟨m,eq.symm,quiet',quiet⟩
    left
    obtain ⟨u,date⟩ := exists_add_of_le (show 3000000000*j.s.high ≤ q by
      rify at mq eq room pos ⊢; linarith only [mq,eq,room,pos,NNReal.coe_nonneg a])
    rw [add_comm] at date
    have ua : a+20*j.s.high ≤ u := by rify at mq eq room pos date ⊢; linarith only [mq,eq,room,pos,date]
    obtain ⟨v,hv,rest⟩ := hole_settles (n:=n) (h:=S+1+20000000000*j.s.high) (u:=u) (w:=S+1) init off post
      (by unfold S; rify at pos ⊢; linarith only [pos]) quiet row far on
      (by rify at ua pos ⊢; linarith only [ua,pos])
      (fun y near t when => empty_before before qp ua date.symm base old near when) le_rfl
      (by unfold S; rify at date qp pd pos ⊢; linarith only [date,qp,pd,pos])
      (by unfold S; rify at date mq eq dp one pos ⊢; linarith only [date,mq,eq,dp,one,pos])
      (by unfold S; rify at long half one pos ⊢; linarith only [long,half,one,pos])
    refine ⟨v,le_trans ?_ hv,rest⟩
    unfold S; rify at pos ⊢; linarith only [pos]
  left
  have cap : q ≤ d+10*j.s.high+1202*halfRead j.s := by
    by_contra! over
    exact Blackout.noLate row owner post (by omega) ((add_le_add_left (bd.trans le_self_add) _).trans over.le)
      over.le qT qT base old
  have capT : q+1000000000*halfRead j.s ≤ T := by
    rify at cap long half pos ⊢; linarith only [cap,long,half,pos]
  obtain ⟨u,date⟩ := exists_add_of_le (show 3000000000*j.s.high ≤ q by
    unfold S at Sq; rify at Sq pos ⊢; linarith only [Sq,pos,NNReal.coe_nonneg d])
  rw [add_comm] at date
  have ud : d+20*j.s.high ≤ u := by unfold S at Sq; rify at Sq date pos ⊢; linarith only [Sq,date,pos]
  obtain ⟨v,hv,rest⟩ := hole_settles (n:=n) (h:=q+1+20000000000*j.s.high) (u:=u) (w:=q+1) init off post
    (by unfold S at Sq; rify at Sq pos ⊢; linarith only [Sq,pos]) quiet row far on
    (by rify at ud pd room pos ⊢; linarith only [ud,pd,room,pos])
    (fun y near t when => empty_before post qT ud date.symm base old near when) le_rfl
    (by rify at date pos ⊢; linarith only [date,pos])
    (by rify at date one pos ⊢; linarith only [date,one,pos])
    (by rify at capT half one pos ⊢; linarith only [capT,half,one,pos])
  exact ⟨v,((le_self_add.trans Sq).trans (le_self_add.trans le_self_add)).trans hv,rest⟩

/-- The one strike, the row before it, and the row T after it. -/
structure Single (j : MachineStage g) (o x X : ℤ) (r a p d b T s : Time) : Prop where
  init : j.startBirth
  band : j.protectedBand o r a T
  hit : j.strike o a T X s
  before : j.clearBand o a p
  post : j.clearBand o d T
  pd : p ≤ d
  dp : d ≤ p+36*j.s.high
  owner : LastOwner (g:=g) j o x b T
  row : cohort j.r j.h o T
  far : Far j o T
  heat : hot j o T
  long : d+12000000000*halfRead j.s ≤ T

namespace Single
variable (f : Single j o x X r a p d b T s)
include f

theorem pT : p ≤ T := f.pd.trans (le_self_add.trans f.long)

/-- The strip before the strike. -/
theorem early (Ep : E ≤ p) (last : cohort j.r j.h o E) :
    Strip j o a (max b (a+10*j.s.high)+1202*halfRead j.s) E := by
  refine ⟨f.init,dry_to f.before Ep,(le_max_right _ _).trans le_self_add,?_,last⟩
  intro v date y base old
  exact Blackout.noLate f.row f.owner f.before (m:=15000000*j.s.Q) (by omega)
    ((add_le_add_left (le_max_left _ _) _).trans date.1)
    ((add_le_add_left (le_max_right _ _) _).trans date.1) (date.2.trans Ep) ((date.2.trans Ep).trans f.pT) base old

/-- The strip after it, from one full row not long before. -/
theorem late (full : cohort j.r j.h o e) (first : a+4*j.s.high ≤ e) (ep : e ≤ p) (near : p ≤ e+halfRead j.s) (bd : b ≤ d) :
    Strip j o d (d+200000*j.s.high) T := by
  obtain ⟨one,half,_⟩ := sizes j
  refine Strip.hit_to f.init f.band f.hit full first (ep.trans f.pd) ?_ f.post le_rfl f.owner bd f.row
  have := f.dp
  rify at this near one half ⊢; linarith only [this,near,one,half]

/-- The row is whole and clear of its cut up to e, just before the strike. -/
theorem across (rows : Clear j o c e) (ca : a+2*j.s.high ≤ c) (ce : c+2*j.s.high ≤ e) (ep : e ≤ p)
    (near : p ≤ e+3000*j.s.high) (bd : b ≤ d) :
    ∃ N : ℕ, (N:Time)+100000000000000000*j.s.high ≤ T ∧ Across j o r T a c e d (d+200000*j.s.high) T N := by
  obtain ⟨one,half,_⟩ := sizes j
  have dp := f.dp
  have pd := f.pd
  have long := f.long
  have full := (rows e ⟨le_self_add.trans ce,le_rfl⟩).1
  have g := f.late full.cohort (by rify at ca ce ⊢; linarith only [ca,ce,one]) ep
    (by rify at near half one ⊢; linarith only [near,half,one]) bd
  have lo := Nat.le_ceil (d+200000*j.s.high+25000000000*j.s.high)
  have hi := Nat.ceil_lt_add_one (a:=d+200000*j.s.high+25000000000*j.s.high) zero_le
  have NT : (⌈d+200000*j.s.high+25000000000*j.s.high⌉₊:Time)+100000000000000000*j.s.high ≤ T := by
    rify at hi long half one ⊢; linarith only [hi,long,half,one]
  exact ⟨_,NT,{ toStrip := g, band := f.band, oa := (add_le_add le_rfl (le_mul_of_one_le_left zero_le (by norm_num))).trans ca, before := ce, rows := rows
                bw := (ep.trans pd).trans le_self_add, start := lo
                cost := by rify at hi dp near one ⊢; linarith only [hi,dp,near,one]
                stop := le_self_add.trans NT, tv := le_self_add.trans NT }⟩

/-- **The period ends around the strike.** -/
theorem cut (rows : Clear j o c e) (ca : a+2*j.s.high ≤ c) (ce : c+2*j.s.high ≤ e) (ep : e ≤ p) (near : p ≤ e+3000*j.s.high)
    (bd : b ≤ d) (old : j.s.U ≤ (stateRow j.r j.h o e (j.s.Q/2)).age.val+100000000000*j.s.Q)
    (time : T+j.s.high ≤ e+j.s.next.high) (be : b+2000*halfRead j.s ≤ e) (ae : a+2000*halfRead j.s ≤ e) :
    ∃ c, e ≤ c+j.s.high ∧ c ≤ T ∧ captures j.r j.h o c := by
  obtain ⟨one,half,_⟩ := sizes j
  obtain ⟨N,NT,path⟩ := f.across rows ca ce ep near bd
  have full := (rows e ⟨le_self_add.trans ce,le_rfl⟩).1
  refine path.captured_old old ((f.early ep full.cohort).reserve ?_ le_rfl) (le_self_add.trans NT) le_rfl f.far time
  rcases le_total b (a+10*j.s.high) with h|h
  · rw [max_eq_right h]; rify at ae half one ⊢; linarith only [ae,half,one]
  rw [max_eq_left h]; rify at be half one ⊢; linarith only [be,half,one]

/-- **The period ends before the strike.** -/
theorem gone (bM : b+10*length j.s ≤ (M:Time)) (aM : a+10*length j.s ≤ (M:Time)) (Mp : (M:Time) ≤ p)
    (row : members j.r j.h o M)
    (old : j.s.U ≤ (stateRow j.r j.h o M (j.s.Q/2)).age.val+4003*j.s.Q)
    (time : T+j.s.high+6*length j.s ≤ (M:Time)+j.s.next.high) :
    ∃ c, (M:Time) ≤ c+6*length j.s ∧ c ≤ T ∧ captures j.r j.h o c := by
  by_contra! no
  obtain ⟨one,half,_⟩ := sizes j
  have wide := Debit.broadWidth j
  have lenBig : 10000000000000000000*halfRead j.s = length j.s := rfl
  have lenHigh : 100000000000000000000*j.s.high ≤ length j.s := by
    rw [←lenBig]; rify at half one ⊢; linarith only [half,one]
  have lenHalf : 10000000000000000000*halfRead j.s ≤ length j.s := le_rfl
  have dp := f.dp
  have pd := f.pd
  have long := f.long
  have pT := f.pT
  have bd : b ≤ d := (le_self_add.trans bM).trans (Mp.trans pd)
  obtain ⟨w₀,ew⟩ : ∃ w₀, w₀ = max b (a+10*j.s.high)+1202*halfRead j.s := ⟨_,rfl⟩
  have strip : ∀ E ≤ p, cohort j.r j.h o E → Strip j o a w₀ E := fun E Ep last => by rw [ew]; exact f.early Ep last
  have warm₀ : a+10*j.s.high ≤ w₀ := by rw [ew]; exact (le_max_right _ _).trans le_self_add
  have w₀M : w₀+9*length j.s ≤ (M:Time) := by
    rw [ew]
    rcases le_total b (a+10*j.s.high) with h|h
    · rw [max_eq_right h]; rify at aM lenHalf half one ⊢; linarith only [aM,lenHalf,half,one]
    rw [max_eq_left h]; rify at bM lenHalf half one ⊢; linarith only [bM,lenHalf,half,one]
  -- the launch row not long before M
  obtain ⟨m₁,eq₁⟩ := exists_add_of_le (show 5*length j.s ≤ (M:Time) from
    ((mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans le_add_self).trans w₀M)
  rw [add_comm] at eq₁
  have w₀m : w₀+4*length j.s ≤ m₁ := by rify at w₀M eq₁ ⊢; linarith only [w₀M,eq₁]
  have fM := strip M Mp row.cohort
  obtain ⟨l,llo,lhi,first,heat⟩ := fM.peak (le_self_add.trans w₀m) (by
    rw [eq₁]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) zero_le))
  have Ml : (M:Time) ≤ l+5*length j.s := by
    rw [eq₁]; exact add_le_add_left (le_self_add.trans llo) _
  have w₀l : w₀+4*length j.s ≤ l := w₀m.trans (le_self_add.trans llo)
  have lw : w₀+20000000000*j.s.high ≤ l := by rify at w₀l lenHigh one ⊢; linarith only [w₀l,lenHigh,one]
  have lp : l+2*j.s.high ≤ p := by rify at lhi eq₁ Mp lenHigh one ⊢; linarith only [lhi,eq₁,Mp,lenHigh,one]
  -- an anchor near or after l and a settled row later
  have finish {z v : Time} (lz : l ≤ z+3*j.s.high) (entry : candidate j.r j.h o z) (anchor : Nineteen.anchor j.r j.h o z)
      (zv : z ≤ v) (vT : v ≤ T) (cand : candidate j.r j.h o v) (full : patient j.r j.h o v) : False := by
    obtain ⟨c,zc,cv,got,_⟩ := Nineteen.first_packet j.gridline entry anchor zv (by
      rify at vT time Ml lz lenHigh one ⊢; linarith only [vT,time,Ml,lz,lenHigh,one]) cand full
    exact no c (by rify at Ml lz zc lenHigh one ⊢; linarith only [Ml,lz,zc,lenHigh,one]) (cv.trans vT) got
  by_cases open' : ∀ s, l ≤ s → s+2*j.s.high ≤ p → ¬Clear j o s p
  · have settle {z : Time} (lz : l ≤ z+3*j.s.high) (zp : z ≤ p) (entry : candidate j.r j.h o z)
        (anchor : Nineteen.anchor j.r j.h o z)
        (turn : ∀ h ≤ p, p ≤ h+halfRead j.s → w₀+20000000000*j.s.high ≤ h → cohort j.r j.h o h →
          ∃ E₀ ≤ p, h ≤ E₀ ∧ cohort j.r j.h o E₀ ∧ ((∃ q : ℕ, w₀+20000000000*j.s.high ≤ (q:Time) ∧
            (q:Time) ≤ E₀ ∧ ¬fullHeat j o q ∧
            ∀ v, (q:Time) ≤ v → v ≤ E₀ → candidate j.r j.h o v → ¬patient j.r j.h o v) ∨
          (members j.r j.h o E₀ ∧
            j.s.U ≤ (stateRow j.r j.h o E₀ (j.s.Q/2)).age.val+2*j.s.Q))) : False := by
      obtain ⟨Z,off⟩ := one_place f.band
      have room : a+100000000000000*j.s.high ≤ p := by
        rify at aM Mp lenHigh one ⊢; linarith only [aM,Mp,lenHigh,one]
      rcases settled_since f.init off f.before f.post pd dp room f.owner bd f.row f.far long with
        ⟨v,dv,vT,cand,full⟩|⟨m,eq,quiet,after⟩
      · exact finish lz entry anchor (zp.trans (pd.trans dv)) vT cand full
      let S := d+3100000000*j.s.high+1
      let N := ⌈S+20000000000*j.s.high⌉₊
      have lo : S+20000000000*j.s.high ≤ (N:Time) := Nat.le_ceil _
      have hi : (N:Time) ≤ S+20000000000*j.s.high+1 := (Nat.ceil_lt_add_one zero_le).le
      have low' : d+23100000000*j.s.high ≤ (N:Time) := by
        unfold S at lo; rify at lo ⊢; linarith only [lo]
      have high' : (N:Time) ≤ p+23100000038*j.s.high := by
        unfold S at hi; rify at hi dp one ⊢; linarith only [hi,dp,one]
      have NT : (N:Time)+100000000000000000*j.s.high ≤ T := by
        rify at high' long half pd one ⊢; linarith only [high',long,half,pd,one]
      have pN : p ≤ (N:Time) := by rify at pd low' one ⊢; linarith only [pd,low',one]
      have post : Strip j o d S T := ⟨f.init,f.post,by unfold S; rify at one ⊢; linarith only [one],after,f.row⟩
      have none (v : Time) (Nv : (N:Time) ≤ v) (vT : v ≤ T) (cand : candidate j.r j.h o v) : ¬patient j.r j.h o v :=
        fun full => finish lz entry anchor (zp.trans (pN.trans Nv)) vT cand full
      have warm (i) (ink : Dusk.Bulk j.s i) : heated j o N i ∧ j.s.Q < 7*Phase.phase j (pitch j o i) N := by
        by_contra! cold
        obtain ⟨v,Nv,vT,cand,full⟩ := post.settle_low lo NT le_rfl f.far ink cold
        exact none v Nv vT cand full
      obtain ⟨c,date⟩ := exists_add_of_le (show 24300000000*j.s.high ≤ (N:Time) by
        rify at low' pd room one ⊢; linarith only [low',pd,room,one,NNReal.coe_nonneg a])
      rw [add_comm] at date
      have ma : a+10000000000000*j.s.high ≤ m := by rify at eq room ⊢; linarith only [eq,room]
      -- a whole row not long before the strike
      let r := m+1+60000000000*j.s.high
      have mr : m+1 ≤ r := le_self_add
      have sr : Spent (g:=g) j o r p := fun v h => quiet v ⟨mr.trans h.1,h.2⟩
      have ar : a+10*j.s.high ≤ r := by unfold r; rify at ma one ⊢; linarith only [ma,one]
      have seen := seen_before (l:=r+12000000000000*j.s.high) (c:=c) f.init off f.before (ar.trans le_self_add)
        (fun v h => sr v ⟨le_self_add.trans h.1,h.2⟩)
        (fun i ink => ⟨(warm i ink).1.1,by have := (warm i ink).2; omega⟩) date.symm
        (by rify at date high' one ⊢; linarith only [date,high',one]) (le_self_add.trans NT)
        (by unfold r; rify at date low' eq pd one ⊢; linarith only [date,low',eq,pd,one])
      have top : r+12000000000000*j.s.high ≤ p := by unfold r; rify at eq one ⊢; linarith only [eq,one]
      obtain ⟨h,⟨rh,hr⟩,_,rows⟩ := choose_short f.init f.before ar sr seen top
      have hp : h ≤ p := hr.trans top
      have mh : m ≤ h := (le_self_add.trans mr).trans rh
      have ph : p ≤ h+halfRead j.s := by rify at mh eq half one ⊢; linarith only [mh,eq,half,one]
      have w₀h : w₀+20000000000*j.s.high ≤ h := by
        rify at w₀l mh eq lp lenHigh one ⊢; linarith only [w₀l,mh,eq,lp,lenHigh,one]
      obtain ⟨E₀,Ep,hE,rowE,turn⟩ := turn h hp ph w₀h (rows h ⟨tsub_le_self,le_rfl⟩)
      have pE : p ≤ E₀+halfRead j.s := ph.trans (add_le_add_left hE _)
      have f₀ := strip E₀ Ep rowE
      have k := f.late rowE (by
        rify at w₀h hE warm₀ one ⊢; linarith only [w₀h,hE,warm₀,one]) Ep pE bd
      have all : ∀ t ∈ Set.Icc (N:Time) T, fullHeat j o t := by
        by_contra some
        obtain ⟨n,Nn,nT,cold⟩ := first_cold f.far.peak.heat some
        have Nn' : (N:Time) ≤ n := Nat.cast_le.mpr Nn
        rcases post.fresh (lo.trans Nn') (by rwa [Nat.ceil_natCast]) nT le_rfl f.far.peak.heat with
          ⟨v,nv,vT,cand,full⟩|⟨k,ink,bad⟩
        · exact none v (Nn'.trans nv) vT cand full
        have top := (f.far k ink).2.1
        change _ ≤ min (posAge j (pitch j o k) T) (j.s.U-posAge j (pitch j o k) T) at top
        unfold Pace.threshold at top
        omega
      obtain ⟨i,ink,small⟩ := low_after_turn (N:=N) f.band f.hit f₀ (by
          rw [ew]
          have := le_max_right b (a+10*j.s.high)
          rify at this half one ⊢; linarith only [this,half,one]) (w₀h.trans hE) k le_rfl (Ep.trans pd)
        (by rify at dp pE half one ⊢; linarith only [dp,pE,half,one])
        (by rify at low' one ⊢; linarith only [low',one])
        (by rify at high' pE half one ⊢; linarith only [high',pE,half,one,NNReal.coe_nonneg (halfRead j.s)])
        (le_self_add.trans NT) le_rfl f.heat all turn
      have := (warm i ink).2
      have le : Phase.phase j (pitch j o i) N ≤ posAge j (pitch j o i) N := min_le_left _ _
      omega
    rcases turn_anchor f.before warm₀ lw first heat lp open' with
      ⟨q,lq,qp,entry,anchor,cold,_⟩|⟨rowB,high,z,bz,zb,entry,anchor⟩
    · refine settle (lq.le.trans le_self_add) qp entry anchor (fun h hp ph wh rowh => ?_)
      have last {E₀ : Time} (Ep : E₀ ≤ p) (qE : (q:Time) ≤ E₀) (v : Time) (qv : (q:Time) ≤ v) (vE : v ≤ E₀)
          (cand : candidate j.r j.h o v) : ¬patient j.r j.h o v := fun full =>
        finish (lq.le.trans le_self_add) entry anchor qv (vE.trans (Ep.trans pT)) cand full
      rcases le_total (q:Time) h with c|c
      · exact ⟨h,hp,le_rfl,rowh,.inl ⟨q,lw.trans lq.le,c,cold,last hp c⟩⟩
      exact ⟨q,qp,c,entry.2.2,.inl ⟨q,lw.trans lq.le,le_rfl,cold,last qp le_rfl⟩⟩
    exact settle ((le_self_add.trans lp).trans bz) zb entry anchor
      (fun h hp ph wh rowh => ⟨p,le_rfl,hp,rowB.cohort,.inr ⟨rowB,high⟩⟩)
  push Not at open'
  obtain ⟨s',ls,sp,clear⟩ := open'
  have rowB := (clear p ⟨le_self_add.trans sp,le_rfl⟩).1
  obtain ⟨N,NT,path⟩ := f.across clear (by
    rify at lw ls warm₀ one ⊢; linarith only [lw,ls,warm₀,one]) sp le_rfl le_self_add bd
  obtain ⟨c,Mc,cT,got⟩ := path.captured (strip p le_rfl rowB.cohort) (by
    rify at w₀M lenHigh one ⊢; linarith only [w₀M,lenHigh,one]) Mp row old NT le_rfl f.far
    (le_self_add.trans time)
  exact no c (Mc.trans (add_le_add le_rfl (by rify at lenHigh one ⊢; linarith only [lenHigh,one]))) cT got

end Single
end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.Single.cut
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.Single.gone
