module

public import Ports.Base

/-! CLAUDE_1, 24 December 2026. §§17.5, 19.5. The row T always has a capture from its own birth on which is recent, or
the strike came long after its birth and there is one less than a period before the strike. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon
open Stage Stage.Pending
open Damage
open Recent
open Cradle.Glass.Onset (fullHeat bulk grid heated)
open WorkBand.Cycle WorkBand.Cycle.Shelter.Duet WorkBand.Cycle.Shelter.Duet.FirstInk
variable {g : Goal} {j : MachineStage g} {o x X y Z : ℤ} {a b c d e p r s t u w E A T m : Time} {M K i n : ℕ}

/-- Nobody lives far from the first strike before the first birth date. -/
theorem no_first_off (init : j.startBirth) (off : ∀ y t, j.strike o 0 T y t → |y-Z| ≤ 15*(j.s.B:ℤ))
    (away : 10*(j.s.next.B:ℤ) ≤ 100*|y-Z|) (tT : t ≤ T) (early : t ≤ 1200*halfRead j.s) : ¬belonging j.A o y t := by
  intro here
  have wide := Debit.broadWidth j
  have body : (100000:ℤ)*j.s.B ≤ j.s.next.B := by
    rw [(limits j.s).1]; push_cast
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 100000 ≤ j.s.Q)) (by positivity)
  have deep : deepPast j.s j.L j.h y t := by
    obtain ⟨k,on,atP⟩ := Cradle.Splice.spot here
    intro v dist r hi _ bad
    have far := abs_sub_le y v Z
    rw [abs_sub_comm y v] at far
    rw [atP] at dist
    have covered := Ten.in_I.mp (protected_pitch on
      (by rw [sub_self,abs_zero];exact_mod_cast (limits j.s).2.1) dist)
    simp only [Bool.false_eq_true,ite_false] at covered
    rw [← atP] at dist
    have pos := Damage.positive j.s
    have := off v r ⟨by unfold Stage.reach;omega,by positivity,hi.trans (add_le_add_left tT _),bad⟩
    omega
  have birth := WorkBand.Cycle.Shelter.Duet.ownerLag (y:=o) init deep here.2 (fun _ _ => here)
  rw [mul_assoc] at birth
  exact birth.not_ge early

/-- Every body has a place far from the strike. -/
theorem far_place (o Z : ℤ) : ∃ n < j.s.Q, ∀ y, |y-pitch j o n| ≤ 4000000*(j.s.B:ℤ) →
    10*(j.s.next.B:ℤ) ≤ 100*|y-Z| := by
  have wide := Debit.broadWidth j
  have posB : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have body : (1000000000:ℤ)*j.s.B ≤ j.s.next.B := by
    rw [(limits j.s).1]; push_cast
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 1000000000 ≤ j.s.Q)) posB.le
  have lastP : pitch j o (j.s.Q-1) = o+(j.s.next.B:ℤ)-j.s.B := by
    rw [(limits j.s).1]
    simp only [pitch,Nineteen.place]
    rw [Nat.cast_sub (by omega : 1 ≤ j.s.Q)]
    push_cast; ring
  have firstP : pitch j o 0 = o := by simp [pitch,Nineteen.place]
  by_cases side : 2*(Z-o) ≤ (j.s.next.B:ℤ)
  · refine ⟨j.s.Q-1,by omega,fun y h => ?_⟩
    rw [lastP] at h
    have := abs_le.mp h
    have := le_abs_self (y-Z)
    omega
  refine ⟨0,by omega,fun y h => ?_⟩
  rw [firstP] at h
  have := abs_le.mp h
  have := neg_le_abs (y-Z)
  omega

/-- No whole row so early. -/
theorem no_first_row (init : j.startBirth) (off : ∀ y t, j.strike o 0 T y t → |y-Z| ≤ 15*(j.s.B:ℤ))
    (row : cohort j.r j.h o t) (tT : t ≤ T) : 1200*halfRead j.s < t := by
  by_contra! early
  obtain ⟨n,on,away⟩ := far_place (g:=g) (j:=j) o Z
  exact no_first_off init off (away _ (by rw [sub_self,abs_zero]; positivity)) tT early (row_mem row on)

/-- A strike at the very beginning: the row settles after it. -/
theorem settles_first (init : j.startBirth) (off : ∀ y t, j.strike o 0 T y t → |y-Z| ≤ 15*(j.s.B:ℤ))
    (post : j.clearBand o d T) (dp : d ≤ 200000000000000*j.s.high)
    (owner : LastOwner (g:=g) j o x b T) (bd : b ≤ d+60000000*j.s.high)
    (row : cohort j.r j.h o T) (far : Far j o T) (long : d+12000000000*halfRead j.s ≤ T) :
    ∃ v, b ≤ v ∧ v ≤ T ∧ candidate j.r j.h o v ∧ patient j.r j.h o v := by
  have pos := Damage.positive j.s
  have wide := Debit.broadWidth j
  obtain ⟨one,half,_⟩ := sizes j
  let S := d+3100000000*j.s.high
  have bS : b ≤ S := by unfold S; rify at bd one ⊢; linarith only [bd,one]
  rcases last_stock (g:=g) (j:=j) (s:=S) (E:=T) o with quiet|⟨q,n,on,Sq,qT,base,old,quiet⟩
  · obtain ⟨n,on,away⟩ := far_place (g:=g) (j:=j) o Z
    obtain ⟨v,hv,rest⟩ := hole_settles (n:=n) (h:=S+1+20000000000*j.s.high) (u:=S) (w:=S+1) init off post
      (by unfold S; rify at pos ⊢; linarith only [pos]) quiet row far on
      (by unfold S; rify at pos ⊢; linarith only [pos,NNReal.coe_nonneg d])
      (fun y near t when => no_first_off init off (away y near)
        (when.2.trans (by unfold S; rify at long half one ⊢; linarith only [long,half,one]))
        (when.2.trans (by unfold S; rify at dp half one ⊢; linarith only [dp,half,one]))) le_rfl
      (by rw [add_assoc]; exact le_self_add)
      (by rify at one ⊢; linarith only [one])
      (by unfold S; rify at long half one pos ⊢; linarith only [long,half,one,pos])
    exact ⟨v,(bS.trans (le_self_add.trans le_self_add)).trans hv,rest⟩
  have cap : q ≤ d+60000000*j.s.high+1202*halfRead j.s := by
    by_contra! over
    exact Blackout.noLate row owner post (by omega) ((add_le_add_left bd _).trans over.le)
      (by rify at over one ⊢; linarith only [over,one]) qT qT base old
  have capT : q+1000000000*halfRead j.s ≤ T := by
    rify at cap long half pos ⊢; linarith only [cap,long,half,pos]
  obtain ⟨u,date⟩ := exists_add_of_le (show 3000000000*j.s.high ≤ q by
    unfold S at Sq; rify at Sq pos ⊢; linarith only [Sq,pos,NNReal.coe_nonneg d])
  rw [add_comm] at date
  have ud : d+20*j.s.high ≤ u := by unfold S at Sq; rify at Sq date pos ⊢; linarith only [Sq,date,pos]
  obtain ⟨v,hv,rest⟩ := hole_settles (n:=n) (h:=q+1+20000000000*j.s.high) (u:=u) (w:=q+1) init off post
    (by unfold S at Sq; rify at Sq pos ⊢; linarith only [Sq,pos]) quiet row far on
    (by rify at ud pos ⊢; linarith only [ud,pos,NNReal.coe_nonneg d])
    (fun y near t when => empty_before post qT ud date.symm base old near when) le_rfl
    (by rify at date pos ⊢; linarith only [date,pos])
    (by rify at date one pos ⊢; linarith only [date,one,pos])
    (by rify at capT half one pos ⊢; linarith only [capT,half,one,pos])
  exact ⟨v,((bS.trans Sq).trans (le_self_add.trans le_self_add)).trans hv,rest⟩

/-- No strike in the band. -/
theorem base_clear (init : j.startBirth) (dry : j.clearBand o a T) (base : a = 0 ∨ a+2*j.s.next.high ≤ T+4*j.s.high)
    (owner : LastOwner (g:=g) j o x b T) (row : cohort j.r j.h o T) (ripe : b+12000000000*halfRead j.s < T) :
    ∃ c, b ≤ c ∧ c ≤ T ∧ captures j.r j.h o c ∧ T ≤ c+j.s.next.high := by
  obtain ⟨one,half,next⟩ := sizes j
  have here := row_mem row (show 0 < j.s.Q by have := Debit.broadWidth j; omega)
  by_cases old : j.s.next.high ≤ T+10000000000000000000000*halfRead j.s
  · obtain ⟨d,ad,modern,long⟩ : ∃ d, a ≤ d ∧ d+10*j.s.high+12000000000*halfRead j.s ≤ T ∧
        d+j.s.next.high ≤ T+10000000000000000000000*halfRead j.s := by
      rcases le_total j.s.next.high T with h|h
      · obtain ⟨d,eq⟩ := exists_add_of_le h
        refine ⟨d,?_,?_,?_⟩
        · rcases base with z|z
          · rw [z]; exact zero_le
          rify at z eq next half one ⊢; linarith only [z,eq,next,half,one]
        · rify at eq next half one ⊢; linarith only [eq,next,half,one]
        rify at eq half one ⊢; linarith only [eq,half,one]
      refine ⟨0,?_,?_,by rw [zero_add]; exact old⟩
      · rcases base with z|z
        · exact z.le
        rify at z h next half one; exfalso; linarith only [z,h,next,half,one,NNReal.coe_nonneg a]
      rify at old next half one ⊢; linarith only [old,next,half,one]
    obtain ⟨c,bc,_,cT,Tc,got⟩ := base_dry init (dry_from dry ad) here owner ripe modern long
    exact ⟨c,bc,cT.le,got,Tc⟩
  push Not at old
  have zero : a = 0 := base.resolve_right (by
    intro z; rify at z old next half one; linarith only [z,old,next,half,one,NNReal.coe_nonneg a])
  subst zero
  have birth := no_first init dry owner.2.1 owner.1.1
  obtain ⟨c,bc,cT,got,_⟩ := youngHome init dry owner
    (by rify at birth half one ⊢; linarith only [birth,half,one])
    (by rify at ripe half one ⊢; linarith only [ripe,half,one]) le_rfl row
  refine ⟨c,bc,cT.le,got,?_⟩
  rify at old half one ⊢; linarith only [old,half,one,NNReal.coe_nonneg c]

/-- One strike in [p,d]. -/
theorem base_struck (init : j.startBirth) (off : ∀ y t, j.strike o a T y t → |y-Z| ≤ 15*(j.s.B:ℤ))
    (base : a = 0 ∨ a+2*j.s.next.high ≤ T+4*j.s.high) (before : p = a ∨ j.clearBand o a p) (post : j.clearBand o d T)
    (ap : a ≤ p) (pd : p ≤ d) (dp : d ≤ p+36*j.s.high)
    (owner : LastOwner (g:=g) j o x b T) (row : cohort j.r j.h o T) (far : Far j o T)
    (ripe : b+12000000000*halfRead j.s < T) (long : d+12000000000*halfRead j.s ≤ T) :
    ∃ c, b ≤ c ∧ c ≤ T ∧ captures j.r j.h o c ∧ (T ≤ c+j.s.next.high ∨
      (T+10000000000*halfRead j.s ≤ c+2*j.s.next.high ∧ T+10000000000000000000000*halfRead j.s ≤ d+j.s.next.high ∧
        ∃ E, cohort j.r j.h o E ∧ E ≤ p ∧ p ≤ E+12000000000*halfRead j.s)) := by
  obtain ⟨one,half,next⟩ := sizes j
  have here := row_mem row (show 0 < j.s.Q by have := Debit.broadWidth j; omega)
  by_cases early : d+j.s.next.high ≤ T+10000000000000000000000*halfRead j.s
  · obtain ⟨c,bc,_,cT,Tc,got⟩ := base_dry init post here owner ripe
      (by rify at early next half one ⊢; linarith only [early,next,half,one]) early
    exact ⟨c,bc,cT.le,got,.inl Tc⟩
  push Not at early
  by_cases young : d+60000000*j.s.high ≤ b
  · obtain ⟨c,bc,cT,got,_⟩ := youngHome init post owner
      (by rify at young one ⊢; linarith only [young,one])
      (by rify at ripe half one ⊢; linarith only [ripe,half,one]) le_rfl row
    exact ⟨c,bc,cT.le,got,.inl (by rify at early young bc half one ⊢; linarith only [early,young,bc,half,one])⟩
  push Not at young
  have deep : a ≠ 0 → a+j.s.next.high ≤ p := fun ne => by
    have z := base.resolve_left ne
    rify at z early dp half one ⊢; linarith only [z,early,dp,half,one]
  have pre : p ≠ 0 → j.clearBand o a p := fun ne => before.resolve_left (fun eq => by
    have z := deep (fun h => ne (eq.trans h))
    rw [eq] at z
    rify at z next half one; linarith only [z,next,half,one])
  by_cases old : b+13000000000*halfRead j.s ≤ p
  · have ne : p ≠ 0 := by
      intro h; rw [h] at old; rify at old half one; linarith only [old,half,one,NNReal.coe_nonneg b]
    obtain ⟨c,bc,cp,pc,got,last⟩ := base_before init (pre ne) (by
        by_cases h : a = 0
        · exact .inl h
        exact .inr (deep h))
      (by rify at pd long half one ⊢; linarith only [pd,long,half,one]) here owner old
    refine ⟨c,bc,cp.le.trans (pd.trans (le_self_add.trans long)),got,.inr ⟨?_,early.le,last⟩⟩
    rify at early dp pc half one ⊢; linarith only [early,dp,pc,half,one]
  push Not at old
  have finish (h : ∃ v, b ≤ v ∧ v ≤ T ∧ candidate j.r j.h o v ∧ patient j.r j.h o v) :
      ∃ c, b ≤ c ∧ c ≤ T ∧ captures j.r j.h o c ∧ T ≤ c+j.s.next.high := by
    obtain ⟨v,bv,vT,cand,full⟩ := h
    have budget : T ≤ b+j.s.next.high := by
      rify at early dp old half one ⊢; linarith only [early,dp,old,half,one]
    obtain ⟨c,bc,cv,got⟩ := relativeCapture owner bv (vT.trans budget) cand full
    exact ⟨c,bc,cv.trans vT,got,budget.trans (add_le_add_left bc _)⟩
  suffices ∃ v, b ≤ v ∧ v ≤ T ∧ candidate j.r j.h o v ∧ patient j.r j.h o v by
    obtain ⟨c,bc,cT,got,Tc⟩ := finish this
    exact ⟨c,bc,cT,got,.inl Tc⟩
  by_cases room : a+100000000000000*j.s.high ≤ p
  · have ne : p ≠ 0 := by
      intro h; rw [h] at room; rify at room one; linarith only [room,one,NNReal.coe_nonneg a]
    refine settles init off (pre ne) post pd dp room owner ?_ row far ripe.le long
    by_cases h : a = 0
    · rcases le_total b p with q|q
      · have dry := pre ne
        rw [h] at dry ⊢
        have birth := no_first init dry q owner.1.1
        rify at birth half one ⊢; linarith only [birth,half,one]
      rw [h] at room ⊢
      rify at room q one ⊢; linarith only [room,q,one]
    have := deep h
    rify at this old next half one ⊢; linarith only [this,old,next,half,one]
  push Not at room
  have zero : a = 0 := by
    by_contra h
    have := deep h
    rify at this room next half one; linarith only [this,room,next,half,one]
  subst zero
  exact settles_first init off post (by rify at dp room one ⊢; linarith only [dp,room,one]) owner young.le row far long

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.base_struck
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.base_clear
