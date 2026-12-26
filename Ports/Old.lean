module

public import Ports.Warm

/-! CLAUDE_1, 24 December 2026. §§17.5, 19.5. One strike, at any time in the life of a row: it settles between
its birth and a later date at which it is alive and past its cut. -/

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

open Ridge Ridge.Barrier Damage Onset
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b c d h l p q r s t u v w A E T : Time} {y z : ℤ} {i k m n N : ℕ}


open Spine Spine.Passage Spine.Passage.Chain in
/-- `Home.choose` with only the room it uses. The earlier terminal band starts at r or four trillion dwells later.
The last switch of a paid cohort has the entire required preceding row. -/
theorem choose_short (init : j.startBirth) (dry : j.clearBand o d T)
    (warm : d+10*j.s.high ≤ r) (spent : Spent (g:=g) j o r T)
    (seen : Sightings j o (r+12000000000000*j.s.high) T)
    (top : r+12000000000000*j.s.high ≤ T) :
    ∃ h ∈ Set.Icc r (r+12000000000000*j.s.high), candidate j.r j.h o h ∧
      ∀ v ∈ Set.Icc (h-900000000000*j.s.high) h, cohort j.r j.h o v := by
  have pos := Damage.positive j.s
  have done : r+(4000000000000*j.s.high+4000000000000*j.s.high)+3014000000000*j.s.high ≤ T := by
    apply le_trans _ top
    rify at pos ⊢;linarith only [pos]
  obtain ⟨a,⟨ra,late⟩,paid⟩ := Home.paid_trial (L:=3014000000000*j.s.high) (jump:=4000000000000*j.s.high) init dry warm
    (by rify at pos ⊢;linarith only [pos]) (by rify at pos ⊢;linarith only [pos]) done
  have cost : a+3014000000000*j.s.high ≤ r+12000000000000*j.s.high := by
    rify at late pos ⊢;linarith only [late,pos]
  have band : Chain.SightBand (g:=g) j o a T := by
    refine ⟨(Damage.checked_from dry).later (warm.trans ra),?_,Span.floor (warm.trans ra),
      fun _ date => spent _ ⟨ra.trans date.1,date.2⟩,cost.trans top,paid⟩
    intro k on D side
    obtain ⟨t,date,mem⟩ := seen k on D side
    exact ⟨t,⟨cost.trans date.1,date.2⟩,mem⟩
  obtain ⟨u,au,stop,row⟩ := band.patientCohort
  let v := u+900000000001*j.s.high
  have av : v ≤ r+12000000000000*j.s.high :=
    stop.trans ((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans cost)
  have reserve := Recall.reserve dry (t:=v) (by
    unfold v
    rify at warm ra au pos ⊢;linarith only [warm,ra,au,pos]) (av.trans top)
  obtain ⟨h,hv,near,hit⟩ :=
    Nineteen.cohort.latest (M:=j.M) (row v ⟨le_self_add,le_rfl⟩)
      j.ground.regular rfl rfl rfl j.ground.tests reserve
  have low : u+900000000000*j.s.high ≤ h := by
    unfold v at near
    rify at near ⊢;linarith only [near]
  refine ⟨h,⟨ra.trans (le_self_add.trans (au.trans (le_self_add.trans low))),hv.trans av⟩,hit,?_⟩
  intro y range
  have start : u ≤ h-900000000000*j.s.high := le_tsub_of_add_le_right low
  exact row y ⟨start.trans range.1,range.2.trans hv⟩

theorem row_mem (row : cohort j.r j.h o t) (on : i < j.s.Q) : belonging j.A o (pitch j o i) t := by
  let z := pitch j o i
  have mem : (atCell j.A ⟨z,t⟩).kind = .member := (row.2 i on).2
  refine ⟨((Twelve.placed z _ (j.data z t).core.property).1 mem).symm.trans ?_,mem⟩
  have res : index (atCell j.A ⟨z,t⟩).toHead = (i:ℤ) := row.1.2 i on
  change z-index (atCell j.A ⟨z,t⟩).toHead*j.s.B = o
  rw [res]
  unfold z Cradle.Splice.pitch Nineteen.place
  ring

theorem dry_to (dry : j.clearBand o a b) (hb : h ≤ b) : j.clearBand o a h :=
  fun x r t lo hi => dry x r t lo (hi.trans (add_le_add_left hb _))

open Thrust in
/-- A site which is not warm at N, a row which is at a middle age at A: settled in between. -/
theorem Thrust.Strip.settle_new (f : Strip j o d w E) (early : w+20000000000*j.s.high ≤ (N:Time)) (NA : (N:Time) ≤ A)
    (done : A ≤ E) (last : fullHeat j o A) (grown : ∀ i, Dusk.Bulk j.s i → j.s.Q+10000000000000000 < 8*posAge j (pitch j o i) A)
    (inside : Dusk.Bulk j.s i) (low : ¬heated j o N i) :
    ∃ v, (N:Time) ≤ v ∧ v ≤ A ∧ candidate j.r j.h o v ∧ patient j.r j.h o v := by
  obtain ⟨m,Nm,mA,cold⟩ := first_cold last (fun all => low (all N ⟨le_rfl,NA⟩ i inside))
  have Nm' : (N:Time) ≤ m := Nat.cast_le.mpr Nm
  rcases f.fresh (early.trans Nm') (by rwa [Nat.ceil_natCast]) mA done last with ⟨v,mv,rest⟩|⟨k,ink,bad⟩
  · exact ⟨v,Nm'.trans mv,rest⟩
  exact absurd (grown k ink) (by omega)

open Thrust in
/-- The same from a hole near the pitch n at u, before the strike. -/
theorem hole_before (init : j.startBirth) (before : j.clearBand o a p) (Ep : E ≤ p) (warm : a+10*j.s.high ≤ w)
    (spent : Spent (g:=g) j o w p) (row : cohort j.r j.h o E) (AE : A ≤ E) (last : fullHeat j o A)
    (grown : ∀ i, Dusk.Bulk j.s i → j.s.Q+10000000000000000 < 8*posAge j (pitch j o i) A)
    (on : n < j.s.Q) (start : a+2*j.s.high ≤ u)
    (none : ∀ y, |y-pitch j o n| ≤ 4000000*(j.s.B:ℤ) → ∀ t ∈ Set.Icc u (u+4*j.s.high), ¬belonging j.A o y t)
    (uw : u ≤ w) (cap : w+20000000000*j.s.high+1 ≤ u+100000000000000*j.s.high) (late : w+20000000000*j.s.high+1 ≤ A) :
    ∃ v, w ≤ v ∧ v ≤ A ∧ candidate j.r j.h o v ∧ patient j.r j.h o v := by
  have wide := Debit.broadWidth j
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have none_hit : ∀ y t, j.strike o a p y t → |y-(0:ℤ)| ≤ 15*(j.s.B:ℤ) := by
    rintro y t ⟨inside,lo,hi,bad⟩
    exact absurd bad (before y inside t lo hi)
  obtain ⟨i,ink,near,away⟩ := pick_site j o 0 on
  have f : Strip j o a w E := ⟨init,dry_to before Ep,warm,fun v date => spent v ⟨date.1,date.2.trans Ep⟩,row⟩
  have lo : w+20000000000*j.s.high ≤ (⌈w+20000000000*j.s.high⌉₊:Time) := Nat.le_ceil _
  have hi : (⌈w+20000000000*j.s.high⌉₊:Time) ≤ w+20000000000*j.s.high+1 := (Nat.ceil_lt_add_one zero_le).le
  obtain ⟨v,Nv,rest⟩ := f.settle_new lo (hi.trans late) AE last grown ink (fun hot => by
    have small := low_after init none_hit (Onset.bulk ink).site away start (uw.trans (le_self_add.trans lo))
      ((hi.trans late).trans (AE.trans Ep)) (hi.trans cap) (fun y close t date => by
        refine none y ?_ t date
        have := abs_sub_le y (pitch j o i) (pitch j o n)
        omega) hot.1
    have := hot.2
    omega)
  exact ⟨v,(le_self_add.trans lo).trans Nv,rest⟩

open Thrust in
/-- One strike in [p,d], a row born well after a, alive and of a middle age at T: it settles between b and T. -/
theorem settles (init : j.startBirth) (off : ∀ y t, j.strike o a T y t → |y-z| ≤ 15*(j.s.B:ℤ))
    (before : j.clearBand o a p) (post : j.clearBand o d T) (pd : p ≤ d) (dp : d ≤ p+36*j.s.high)
    (room : a+100000000000000*j.s.high ≤ p) (owner : LastOwner (g:=g) j o x b T) (young : a+4000000000*j.s.high ≤ b)
    (row : cohort j.r j.h o T) (far : Far j o T)
    (ripe : b+12000000000*halfRead j.s ≤ T) (long : d+12000000000*halfRead j.s ≤ T) :
    ∃ v, b ≤ v ∧ v ≤ T ∧ candidate j.r j.h o v ∧ patient j.r j.h o v := by
  rcases settled_or_old init off before post pd dp room owner row far ripe long with done|⟨m,eq,bm,quiet,after⟩
  · exact done
  have pos := Damage.positive j.s
  have wide := Debit.broadWidth j
  have posB : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have one : (1:Time) ≤ j.s.high := by
    unfold Level.high
    exact_mod_cast (show 1 ≤ Eleven.upper j.s.plan.R j.s.n from (scales_pos j.s.plan.large j.s.n).2.2)
  have size : 1000000000000000000000000000000*j.s.high ≤ halfRead j.s := by
    unfold halfRead
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 1000000000000000000000000000000 ≤ j.s.Q)) zero_le
  let S := d+3100000000*j.s.high+1
  let N := ⌈S+20000000000*j.s.high⌉₊
  have lo : S+20000000000*j.s.high ≤ (N:Time) := Nat.le_ceil _
  have hi : (N:Time) ≤ S+20000000000*j.s.high+1 := (Nat.ceil_lt_add_one zero_le).le
  have low' : d+23100000000*j.s.high ≤ (N:Time) := by
    unfold S at lo; rify at lo ⊢; linarith only [lo]
  have high' : (N:Time) ≤ p+23100000038*j.s.high := by
    unfold S at hi; rify at hi dp one ⊢; linarith only [hi,dp,one]
  have NT : (N:Time)+100000000000000000*j.s.high ≤ T := by
    rify at high' long size pd pos ⊢; linarith only [high',long,size,pd,pos]
  have bN : b ≤ (N:Time) := by
    rify at bm eq pd low' pos ⊢; linarith only [bm,eq,pd,low',pos]
  have strip : Strip j o d S T := ⟨init,post,by unfold S; rify at pos ⊢; linarith only [pos],after,row⟩
  by_cases some : ∃ i, Dusk.Bulk j.s i ∧ (heated j o N i → 7*Phase.phase j (pitch j o i) N ≤ j.s.Q)
  · obtain ⟨i,ink,low⟩ := some
    obtain ⟨v,Nv,vT,rest⟩ := strip.settle_low lo NT le_rfl far ink low
    exact ⟨v,bN.trans Nv,vT,rest⟩
  push Not at some
  obtain ⟨c,date⟩ := exists_add_of_le (show 24300000000*j.s.high ≤ (N:Time) by
    rify at low' pd room pos ⊢; linarith only [low',pd,room,pos,NNReal.coe_nonneg a])
  rw [add_comm] at date
  have ma : a+10000000000000*j.s.high ≤ m := by rify at eq room ⊢; linarith only [eq,room]
  -- the whole row, twenty trillion dwells or more before the strike
  let r := m+1+60000000000*j.s.high
  have mr : m+1 ≤ r := le_self_add
  have sr : Spent (g:=g) j o r p := fun v h => quiet v ⟨mr.trans h.1,h.2⟩
  have ar : a+10*j.s.high ≤ r := by unfold r; rify at ma pos ⊢; linarith only [ma,pos]
  have seen := seen_before (l:=r+12000000000000*j.s.high) (c:=c) init off before (ar.trans le_self_add)
    (fun v h => sr v ⟨le_self_add.trans h.1,h.2⟩)
    (fun i ink => ⟨(some i ink).1.1,by have := (some i ink).2; omega⟩) date.symm
    (by rify at date high' pos ⊢; linarith only [date,high',pos]) (le_self_add.trans NT)
    (by unfold r; rify at date low' eq pd one pos ⊢; linarith only [date,low',eq,pd,one,pos])
  have top : r+12000000000000*j.s.high ≤ p := by unfold r; rify at eq one pos ⊢; linarith only [eq,one,pos]
  obtain ⟨h,⟨rh,hr⟩,_,rows⟩ := choose_short init before ar sr seen top
  have hp : h ≤ p := hr.trans top
  obtain ⟨A,dA⟩ := exists_add_of_le (show 10000000000*j.s.high ≤ h by
    unfold r at rh; rify at rh pos ⊢; linarith only [rh,pos,NNReal.coe_nonneg m])
  rw [add_comm] at dA
  have Ah : A ≤ h := by rw [dA]; exact le_self_add
  have Am : m+1+50000000000*j.s.high ≤ A := by
    unfold r at rh; rify at rh dA ⊢; linarith only [rh,dA]
  have near_row (v : Time) (l : A ≤ v+4*j.s.high) (u : v ≤ h) : cohort j.r j.h o v := by
    refine rows v ⟨tsub_le_iff_right.mpr ?_,u⟩
    rify at l dA pos ⊢; linarith only [l,dA,pos]
  have old : ∀ i, Dusk.Bulk j.s i → belonging j.A o (pitch j o i) A ∧
      j.s.Q < 7*Phase.phase j (pitch j o i) A+100000000000000000000000 := by
    intro k ink
    have onk := (Onset.bulk ink).site
    have hereA := row_mem (near_row A le_self_add Ah) onk
    refine ⟨hereA,?_⟩
    obtain ⟨i,ini,close,away⟩ := pick_site j o z onk
    obtain ⟨u,du⟩ := exists_add_of_le (show 4*j.s.high ≤ A by rify at Am pos ⊢; linarith only [Am,pos,NNReal.coe_nonneg m])
    rw [add_comm] at du
    have ua : a+2*j.s.high ≤ u := by rify at du Am ma pos ⊢; linarith only [du,Am,ma,pos]
    have calm (y : ℤ) (near : |y-pitch j o i| ≤ 1000000*(j.s.B:ℤ)) : Frontier.Quiet j.s j.L j.h y u (N:Time) := by
      refine quiet_off off (Onset.bulk ini).site near ?_ ua (le_self_add.trans NT)
      have := abs_sub_le (pitch j o i) y z
      rw [abs_sub_comm (pitch j o i) y] at this
      omega
    have ready : 2*j.s.high ≤ u := le_add_self.trans ua
    have uN : u ≤ (N:Time) := by rify at du Ah hp low' pd pos ⊢; linarith only [du,Ah,hp,low',pd,pos]
    have read : Debit.Wide.Slice j o (pitch j o i) u (N:Time) :=
      ⟨init,by rify at du Am high' eq pos ⊢; linarith only [du,Am,high',eq,pos],
        fun y _ near t date => j.quiet_see (calm y near) ready date.1 date.2⟩
    have hot := some i ini
    obtain ⟨y,yi,s,ds,mem,cost⟩ := Debit.Wide.back i read
      (fun y h => j.quiet_column (calm y h.2) ready) hot.1.1 uN (by have := hot.2; omega)
    obtain ⟨n,onn,rfl⟩ := Cradle.Splice.spot mem
    have sA : s ≤ A := ds.2.trans du.ge
    have As : A ≤ s+4*j.s.high := du.le.trans (add_le_add_left ds.1 _)
    have rs := near_row s As (sA.trans Ah)
    have g1 := gap_sites (m:=1000000) (by exact_mod_cast yi)
    have g2 := gap_sites (m:=2300000) (by exact_mod_cast close)
    have across := cohort_near (n:=3300000) rs onk onn (by omega) (by omega)
    have f : Strip j o a (m+1) h := ⟨init,dry_to before hp,by rify at ma pos ⊢; linarith only [ma,pos],
      fun v date => quiet v ⟨date.1,date.2.trans hp⟩,near_row h (Ah.trans le_self_add) le_rfl⟩
    have drift := f.near_drift ink (by rify at As Am pos ⊢; linarith only [As,Am,pos]) sA
      (As.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _))
      (by rify at sA dA pos ⊢; linarith only [sA,dA,pos]) (row_mem rs onk) hereA
    have := hot.2
    omega
  have last : fullHeat j o A := fun i ink => ⟨(old i ink).1,by have := (old i ink).2; omega⟩
  have grown : ∀ i, Dusk.Bulk j.s i → j.s.Q+10000000000000000 < 8*posAge j (pitch j o i) A := by
    intro i ink
    have := (old i ink).2
    have le : Phase.phase j (pitch j o i) A ≤ posAge j (pitch j o i) A := min_le_left _ _
    omega
  have rowh := near_row h (Ah.trans le_self_add) le_rfl
  have AT : A ≤ T := Ah.trans (hp.trans (by rify at low' pd NT pos ⊢; linarith only [low',pd,NT,pos]))
  rcases last_stock (g:=g) (j:=j) (s:=b) (E:=p) o with still|⟨q,n,on,bq,qp,base,stock,still⟩
  · obtain ⟨u,du⟩ := exists_add_of_le (show 10*j.s.high ≤ b by rify at young pos ⊢; linarith only [young,pos,NNReal.coe_nonneg a])
    rw [add_comm] at du
    obtain ⟨v,bv,vA,rest⟩ := hole_before (n:=0) (u:=u) (w:=b+1) init before hp
      (by rify at young pos ⊢; linarith only [young,pos]) still rowh Ah last grown (by omega)
      (by rify at young du pos ⊢; linarith only [young,du,pos])
      (fun y _ t date => birth_none owner.1 du.symm date y)
      (by rify at du pos ⊢; linarith only [du,pos])
      (by rify at du one pos ⊢; linarith only [du,one,pos])
      (by rify at bm Am one pos ⊢; linarith only [bm,Am,one,pos])
    exact ⟨v,le_self_add.trans bv,vA.trans AT,rest⟩
  have qm : q ≤ m+1 := by
    by_contra! gt
    exact quiet q ⟨gt.le,qp⟩ _ base stock
  obtain ⟨u,du⟩ := exists_add_of_le (show 3000000000*j.s.high ≤ q by
    rify at young bq pos ⊢; linarith only [young,bq,pos,NNReal.coe_nonneg a])
  rw [add_comm] at du
  have ua : a+20*j.s.high ≤ u := by rify at young bq du pos ⊢; linarith only [young,bq,du,pos]
  obtain ⟨v,qv,vA,rest⟩ := hole_before (n:=n) (u:=u) (w:=q+1) init before hp
    (by rify at ua du pos ⊢; linarith only [ua,du,pos]) still rowh Ah last grown on
    (by rify at ua pos ⊢; linarith only [ua,pos])
    (fun y near t when => empty_before before qp ua du.symm base stock near when)
    (by rify at du pos ⊢; linarith only [du,pos])
    (by rify at du one pos ⊢; linarith only [du,one,pos])
    (by rify at qm Am one pos ⊢; linarith only [qm,Am,one,pos])
  exact ⟨v,bq.trans (le_self_add.trans qv),vA.trans AT,rest⟩

end
end Gacs.Paper.Frontier.Cradle.Glass
#print axioms Gacs.Paper.Frontier.Cradle.Glass.settles
