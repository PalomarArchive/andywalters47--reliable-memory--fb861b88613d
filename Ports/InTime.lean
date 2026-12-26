module

public import Ports.Rise
public import Ports.Rate
public import Ports.Life

/-! CLAUDE_1, 24 December 2026. §§16, 17.5, 19.5. A period ends in time. From any capture on, the row comes to its
six-Q cut within 33/32 of an upper dwell, with or without the one strike of its band. No displayed letter is needed. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open Splice Gap15 Seventeen.Locus Ribbon
open Stage Stage.Pending
open Damage
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
variable {g : Goal} {j : MachineStage g} {o : ℤ} {a b t w : Time} {i n : ℕ}

/-- The dwells which a column still has before the end of its period. -/
def leftOver (j : MachineStage g) (o : ℤ) (t : Time) (n : ℕ) : Time :=
  ((132*(j.s.U-(stateRow j.r j.h o t n).age.val):ℕ):Time)*j.s.high

/-- **Time and age together**, up to the cut itself. -/
theorem spent (body : j.BodyStrip o a b i) (on : n < j.s.Q) (late : EarlyStrip.margin j a ≤ w) (wt : w ≤ t) (tb : t ≤ b) :
    t+leftOver j o t n ≤ w+10000000000000*halfRead j.s+leftOver j o w n := by
  have H : 0 < j.s.high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have q := (stages j.s).1
  have less {p r : Time} (lp : EarlyStrip.margin j a ≤ p) (pr : p ≤ r) (rb : r ≤ b) :
      leftOver j o r n ≤ leftOver j o p n := by
    have up := body.monotone on lp pr rb
    unfold leftOver
    refine mul_le_mul_of_nonneg_right ?_ zero_le
    exact_mod_cast (show 132*(j.s.U-(stateRow j.r j.h o r n).age.val) ≤ 132*(j.s.U-(stateRow j.r j.h o p n).age.val) by omega)
  have hR : (j.s.Q:Time)*j.s.high = halfRead j.s := rfl
  have stop : stopAt j.s+shrinkAges*j.s.Q = j.s.U := by have := body.fund.fit; omega
  rw [show shrinkAges = 10200000000 from rfl] at stop
  by_cases soon : t ≤ w+6000000000000*halfRead j.s+2000*halfRead j.s
  · have h := less late wt tb
    have p := NNReal.coe_nonneg (halfRead j.s)
    rify at soon h ⊢; linarith only [soon,h,p]
  push Not at soon
  obtain ⟨z,zt⟩ := exists_add_of_le (show 6000000000000*halfRead j.s ≤ t from
    (le_add_self.trans le_self_add).trans soon.le)
  have wz : w+2000*halfRead j.s ≤ z := by
    rw [zt] at soon; rify at soon ⊢; linarith only [soon]
  have zt' : z ≤ t := by rw [zt]; exact le_add_self
  have wz' : w ≤ z := le_self_add.trans wz
  have young : (stateRow j.r j.h o z n).age.val ≤ stopAt j.s := by
    by_contra! old
    have big : 10200000004*j.s.Q ≤ j.s.U := by obtain ⟨s1,s2,s3,s4⟩ := shares j; omega
    have fin := body.ends on (late.trans wz') (by change stopAt j.s+10200000000*j.s.Q = j.s.U at stop; omega)
    have small : 132*(j.s.U-(stateRow j.r j.h o z n).age.val) ≤ 132*(10200000000*j.s.Q) := by
      change stopAt j.s+10200000000*j.s.Q = j.s.U at stop; omega
    have small' : ((132*(j.s.U-(stateRow j.r j.h o z n).age.val):ℕ):Time)*j.s.high ≤ 1346400000000*halfRead j.s := by
      refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr small) zero_le).trans (le_of_eq ?_)
      rw [←hR]; push_cast; ring
    have p : 0 < halfRead j.s := by
      rw [←hR]; exact mul_pos (Nat.cast_pos.mpr (by omega)) H
    have e : 20000*(j.s.Q:Time)*j.s.high = 20000*halfRead j.s := by rw [mul_assoc,hR]
    rw [e] at fin
    have f := tb.trans fin
    rw [zt] at f
    rify at f small' p; linarith only [f,small',p]
  have price := body.risen on late ((body.monotone on late wz' (zt'.trans tb)).trans young) (by rw [mul_assoc,hR]; exact wz) (zt'.trans tb)
  have l := less (late.trans wz') zt' tb
  have e : 1900*(j.s.Q:Time)*j.s.high = 1900*halfRead j.s := by rw [mul_assoc,hR]
  rw [e] at price
  change z+leftOver j o z n ≤ w+1900*halfRead j.s+leftOver j o w n at price
  have p := NNReal.coe_nonneg (halfRead j.s)
  rw [zt]
  rw [zt] at l
  rify at price l ⊢; linarith only [price,l,p]

/-- A whole period costs less than one upper dwell, with much to spare. -/
theorem left_all (j : MachineStage g) (o : ℤ) (t : Time) (n : ℕ) :
    leftOver j o t n+10000000000000000000000000000000000000000*halfRead j.s ≤ j.s.next.high := by
  have hi : 10000000000000000000000000000000000000000 ≤ j.s.plan.R :=
    (by decide : 10000000000000000000000000000000000000000 ≤ Lift21.wideEnough).trans (Assembly.receiver.room g)
  have bound := period_factors j.s.plan.large j.s.n
  rw [Twelve.elapsed] at bound
  have wide := Nat.mul_le_mul_right j.s.Q hi
  have h1 : j.s.next.high = ((Eleven.hiFactor j.s.plan.R j.s.n:ℕ):Time)*j.s.high := by
    change ((Eleven.upper j.s.plan.R (j.s.n+1):ℕ):Time) = _*((Eleven.upper j.s.plan.R j.s.n:ℕ):Time)
    rw [Eleven.upper]
    push_cast
    ring
  have h2 := bound.2
  change _ = 132*j.s.U+j.s.plan.R*j.s.Q at h2
  have less : 132*(j.s.U-(stateRow j.r j.h o t n).age.val)+10000000000000000000000000000000000000000*j.s.Q ≤ Eleven.hiFactor j.s.plan.R j.s.n := by
    omega
  have := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=Time).mpr less) (zero_le (a:=j.s.high))
  rw [h1]
  refine le_trans (le_of_eq ?_) this
  unfold leftOver halfRead
  push_cast
  ring

/-- **The period ends well within one upper dwell**, strike or not. -/
theorem in_dwell {p : j.RecoveryWindow} (init : j.startBirth) (first : captures j.r j.h p.y p.u)
    (band : j.protectedBand p.y p.a p.u p.v) (long : p.u+j.s.next.high ≤ p.v+1000000000000000000000000000000000000000*halfRead j.s) :
    ∃ i m, Ascent p i m := by
  have room : 400000000 ≤ j.s.plan.R := WorkBand.Cycle.Shelter.room_big g j
  have opening := p.opening_of_capture first
  obtain ⟨z,eq⟩ := p.window_start opening
  obtain ⟨k,site,shield⟩ := p.select_patch room eq.ge
  have paid {u : Time} (h : u ∈ Set.Icc p.u p.v)
      (ready : ∀ w ∈ Set.Ico p.u u, j.beforeEndOn p.y k w) : p.costed k u := by
    apply p.costed_incident (Gap15.affordable room) _ site opening eq shield h
      (fun w g => (ready w g).below)
    intro w r s l g'
    exact (GTargets.every_window g j init p) ⟨g',fun t date => ready t ⟨date.1,date.2.trans_lt l⟩,.inl rfl,p.unspread_still rfl _,.inl rfl⟩
  have late : ∃ w ∈ Set.Icc p.u p.v, ¬j.beforeEndOn p.y k w := by
    by_contra! early
    have uv : p.u ≤ p.v := by
      have huge : 10000000000000000000000000000000000000000*halfRead j.s ≤ j.s.next.high := le_add_self.trans (left_all j p.y p.u k)
      have := NNReal.coe_nonneg (halfRead j.s)
      rify at long huge ⊢; linarith only [long,this,huge]
    have all (m : Time) (h : m ∈ Set.Icc p.u p.v) : p.costed k m := paid h (fun w d => early w ⟨d.1,d.2.le.trans h.2⟩)
    obtain ⟨live,cool⟩ := patch_readyOn (site.space.smaller (by decide : Twelve.reach ≤ 1000000000))
      (shield.sub (by decide) (le_self_add.trans eq.le) le_rfl) uv (fun m h => (all m h).1)
    have carry : Curtain.carries p k p.u p.v := ⟨live,fun m d => (all m ⟨d.1,d.2.le⟩).2.1,cool⟩
    have wideQ := Debit.broadWidth j
    have on : k < j.s.Q := by have := site.left; have := site.right; omega
    have inner : 0 < k ∧ k+1 < j.s.Q := by have := site.left; have := site.right; omega
    obtain ⟨one,half,big⟩ := sizes j
    have fund := Gap15.affordable (s:=j.s) room
    have low (t : Time) (h : t ∈ Set.Icc p.u p.v) : j.belowAt p.y k t := by
      have := early t h
      change (stateRow j.r j.h p.y t k).age.val+6*j.s.Q < j.s.U at this
      change (stateRow j.r j.h p.y t k).age.val+j.s.Q < j.s.U
      omega
    have whole {d E t : Time} (dry : j.clearBand p.y d E) (dt : d+61000000*j.s.high ≤ t ∨ d = p.u) (ut : p.u ≤ t)
        (tE : t ≤ E) (Ev : E ≤ p.v) : members j.r j.h p.y t := by
      by_contra no
      obtain ⟨v,hit,hi,lo⟩ := (paid_of_costed p (all t ⟨ut,tE.trans Ev⟩)).2.2 no
      refine no_smudge dry ?_ (hi.trans (add_le_add_left tE _)) hit.2
      rcases dt with dt|dt
      · rify at dt lo one ⊢; linarith only [dt,lo,one]
      rw [dt]
      exact hit.1.trans (lt_add_of_pos_right _ (mul_pos (by norm_num) (zero_lt_one.trans_le one)))
    have body {d x E : Time} (dry : j.clearBand p.y d E) (dt : d+61000000*j.s.high ≤ x ∨ d = p.u) (dx : d+j.s.high ≤ x)
        (ux : p.u ≤ x) (xE : x ≤ E) (Ev : E ≤ p.v) : j.BodyStrip p.y x E k :=
      j.body_warm_gate fund dry dx xE ⟨inner.1,inner.2,fun v dv _ =>
        whole dry (dt.imp_left (fun h => h.trans dv.1)) (ux.trans dv.1) dv.2 Ev,
        fun v dv => low v ⟨ux.trans dv.1,dv.2.le.trans Ev⟩⟩
    have total (t : Time) := left_all j p.y t k
    have huge : 10000000000000000000000000000000000000000*halfRead j.s ≤ j.s.next.high := le_add_self.trans (total p.u)
    have front {E : Time} (dry : j.clearBand p.y p.u E) (Ev : E ≤ p.v) (far : p.u+1000000000*j.s.high ≤ E) :
        E+leftOver j p.y E k ≤ p.u+10000000001000*halfRead j.s+leftOver j p.y (EarlyStrip.margin j (p.u+j.s.high)) k := by
      have xE : p.u+j.s.high ≤ E := by rify at far one ⊢; linarith only [far,one]
      have wE : EarlyStrip.margin j (p.u+j.s.high) ≤ E := by
        unfold EarlyStrip.margin; rify at far one ⊢; linarith only [far,one]
      have h := spent (body dry (.inr rfl) le_rfl le_self_add xE Ev) on le_rfl wE le_rfl
      unfold EarlyStrip.margin at h ⊢
      rify at h half ⊢; linarith only [h,half,NNReal.coe_nonneg j.s.high]
    rcases j.split_band band uv with dry|⟨P,q,uP,Pv,_,qP,before,post⟩
    · have far : p.u+1000000000*j.s.high ≤ p.v := by
        rify at long half huge one ⊢; linarith only [long,half,huge,one]
      have h := front dry le_rfl far
      have t := total (EarlyStrip.margin j (p.u+j.s.high))
      have z := NNReal.coe_nonneg (leftOver j p.y p.v k)
      rify at h t long half huge one z; linarith only [h,t,long,half,huge,one,z]
    obtain ⟨x,hx⟩ : ∃ x, q+61000000*j.s.high = x := ⟨_,rfl⟩
    by_cases short : p.v ≤ EarlyStrip.margin j x
    · -- the strike is at the very end
      by_cases near : P < p.u+1000000000*j.s.high
      · unfold EarlyStrip.margin at short
        rw [←hx] at short
        rify at short near qP long half huge one; linarith only [short,near,qP,long,half,huge,one]
      push Not at near
      have dry : j.clearBand p.y p.u P := before.resolve_left (by
        intro h
        rw [h] at near
        rify at near one; linarith only [near,one])
      have h := front dry Pv near
      have t := total (EarlyStrip.margin j (p.u+j.s.high))
      have z := NNReal.coe_nonneg (leftOver j p.y P k)
      unfold EarlyStrip.margin at short
      rw [←hx] at short
      rify at h t long half huge one short qP z; linarith only [h,t,long,half,huge,one,short,qP,z]
    push Not at short
    have ux : p.u ≤ x := by
      rename_i Pq
      exact (uP.trans Pq).trans (le_self_add.trans hx.le)
    have xv : x ≤ p.v := le_self_add.trans short.le
    have back := spent (body post (.inl hx.le) ((add_le_add_right (by
      have := mul_le_mul_of_nonneg_right (show (1:Time) ≤ 61000000 by norm_num) (zero_le : (0:Time) ≤ j.s.high)
      rwa [one_mul] at this) _).trans hx.le) ux xv le_rfl) on le_rfl short.le le_rfl
    have z := NNReal.coe_nonneg (leftOver j p.y p.v k)
    by_cases near : P < p.u+1000000000*j.s.high
    · have t := total (EarlyStrip.margin j x)
      have m : EarlyStrip.margin j x = q+61000000*j.s.high+2820*j.s.high := by rw [←hx]; rfl
      have me := congrArg (fun y : Time => (y:ℝ)) m
      push_cast at me
      rify at back near t qP long half huge one; linarith only [back,near,t,qP,long,half,huge,one,z,me]
    push Not at near
    have dry : j.clearBand p.y p.u P := before.resolve_left (by
      intro h
      rw [h] at near
      rify at near one; linarith only [near,one])
    have h := front dry Pv near
    have t := total (EarlyStrip.margin j (p.u+j.s.high))
    have m : EarlyStrip.margin j x = q+61000000*j.s.high+2820*j.s.high := by rw [←hx]; rfl
    have me := congrArg (fun y : Time => (y:ℝ)) m
    push_cast at me
    have pin : j.pinTime p.u Twelve.reach ≤ P := by
      refine le_trans ?_ near
      rw [j.pin_cost]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
    have order : P ≤ EarlyStrip.margin j x := by
      rename_i Pq
      exact Pq.trans (by rw [m]; exact le_self_add.trans le_self_add)
    have older := Curtain.clock carry pin order short.le
    change (stateRow j.r j.h p.y P k).age.val ≤ (stateRow j.r j.h p.y (EarlyStrip.margin j x) k).age.val at older
    have less : leftOver j p.y (EarlyStrip.margin j x) k ≤ leftOver j p.y P k := by
      unfold leftOver
      refine mul_le_mul_of_nonneg_right ?_ zero_le
      exact_mod_cast (show 132*(j.s.U-(stateRow j.r j.h p.y (EarlyStrip.margin j x) k).age.val) ≤
        132*(j.s.U-(stateRow j.r j.h p.y P k).age.val) by omega)
    rify at back h t less qP long half huge one
    linarith only [back,h,t,less,qP,long,half,huge,one,z,me]
  obtain ⟨w,date,beyond⟩ := late
  have early := site.young first.2.1.now.1 first.2.1.now.2
  have before : j.beforeEndOn p.y k p.u := by
    change (stateRow j.r j.h p.y p.u k).age.val+6*j.s.Q < j.s.U
    unfold Level.U Level.stop
    have := (stages j.s).1
    omega
  let B := fun c => (j.A.F c).age.on + 6*j.s.Q < j.s.U
  obtain ⟨t,ut,tw,_,finish,pre⟩ := Seventeen.firstExit (P:=B) (x:=WorkBand.point j p.y k)
    j.ground.regular.right j.ground.regular.finite date.1 before beyond
  have tv := tw.trans date.2
  have all (m : Time) (h : m ∈ Set.Icc p.u t) :=
    paid (u:=m) ⟨h.1,h.2.trans tv⟩ (fun l d => pre l d.1 (d.2.trans_le h.2))
  obtain ⟨live,_⟩ := patch_readyOn (site.space.smaller (by decide : Twelve.reach ≤ 1000000000))
    (shield.sub (by decide) (le_self_add.trans eq.le) tv) ut.le (fun m h => (all m h).1)
  exact ⟨k,t,site,⟨ut.le,tv⟩,live,fun m h => paid_of_costed p (all m h),early,fun l d => pre l d.1 d.2,finish,z,eq,shield⟩

theorem in_time {p : j.RecoveryWindow} (init : j.startBirth) (first : captures j.r j.h p.y p.u)
    (band : j.protectedBand p.y p.a p.u p.v) (long : 32*p.u+33*j.s.next.high ≤ 32*p.v) :
    ∃ i m, Ascent p i m := by
  refine in_dwell init first band ?_
  have a := NNReal.coe_nonneg j.s.next.high
  have b := NNReal.coe_nonneg (halfRead j.s)
  rify at long ⊢; linarith only [long,a,b]

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.in_time
