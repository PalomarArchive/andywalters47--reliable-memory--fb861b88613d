module

public import Ports.Strike
public import Survey23.StampYoung
public import Sunrise23.Owner
public import Spent21.Capture
public import Gacs.Paper.Frontier.DuetOwnerLag

/-! CLAUDE_1, 24 December 2026. §§17.5, 19.5. A capture of the row T that is recent enough: after a strike, before it,
for a young row and for a strike at the very beginning. -/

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
variable {g : Goal} {j : MachineStage g} {o x X y : ℤ} {a b c d e p r t w E A T m : Time} {M K i n : ℕ}

theorem dry_from (dry : j.clearBand o a T) (ad : a ≤ d) : j.clearBand o d T :=
  fun x r t lo hi => dry x r t (ad.trans_lt lo) hi

/-- Every slot of a row alive at the end of a clean band. -/
theorem survey (init : j.startBirth) (dry : j.clearBand o d T) (here : belonging j.A o y T)
    (owner : LastOwner (g:=g) j o x b T) (old : b+12000000000*halfRead j.s < T) : SurveyAt (g:=g) j o b d T := by
  refine ⟨old,fun r start early long => ?_⟩
  obtain ⟨h,range,cand,_⟩ := Home.slot init dry here owner start early long
  exact ⟨h,range,cand⟩

/-- A long enough clean band before T. -/
theorem base_dry (init : j.startBirth) (dry : j.clearBand o d T) (here : belonging j.A o y T)
    (owner : LastOwner (g:=g) j o x b T) (old : b+12000000000*halfRead j.s < T)
    (modern : d+10*j.s.high+12000000000*halfRead j.s ≤ T)
    (long : d+j.s.next.high ≤ T+10000000000000000000000*halfRead j.s) :
    ∃ c, b ≤ c ∧ d+3*j.s.high ≤ c ∧ c < T ∧ T ≤ c+j.s.next.high ∧ captures j.r j.h o c := by
  obtain ⟨E,eq⟩ := exists_add_of_le (show 11000000000*halfRead j.s ≤ T from
    (mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans (le_add_self.trans old.le))
  rw [add_comm] at eq
  obtain ⟨c,bc,dc,cE,Tc,got,_⟩ := dataStampAfter init dry owner modern long (survey init dry here owner old) eq.symm
  exact ⟨c,bc,dc,cE.trans_le (by rw [eq]; exact le_self_add),Tc,got⟩

/-- Births in a clean past are not early. -/
theorem no_first (init : j.startBirth) (dry : j.clearBand o 0 T) (bT : t ≤ T) (here : belonging j.A o x t) :
    1200*halfRead j.s < t := by
  have deep : deepPast j.s j.L j.h x t := by
    obtain ⟨k,on,atP⟩ := Cradle.Splice.spot here
    intro v dist r hi _
    rw [atP] at dist
    have covered := Ten.in_I.mp (protected_pitch on
      (by rw [sub_self,abs_zero];exact_mod_cast (limits j.s).2.1) dist)
    simp only [Bool.false_eq_true,ite_false] at covered
    refine dry v (by unfold Stage.reach;omega) r ?_ (hi.trans (add_le_add_left bT _))
    have := Damage.positive j.s
    positivity
  have birth := WorkBand.Cycle.Shelter.Duet.ownerLag (y:=o) init deep here.2 (fun _ _ => here)
  rw [mul_assoc] at birth
  exact birth

/-- **The row was there well before the strike**: a capture less than one period before the strike, and a whole row not
long before the strike. -/
theorem base_before (init : j.startBirth) (before : j.clearBand o a p) (base : a = 0 ∨ a+j.s.next.high ≤ p)
    (pT : p+500*halfRead j.s ≤ T) (here : belonging j.A o y T) (owner : LastOwner (g:=g) j o x b T)
    (old : b+13000000000*halfRead j.s ≤ p) :
    ∃ c, b ≤ c ∧ c < p ∧ p ≤ c+j.s.next.high+603*halfRead j.s ∧ captures j.r j.h o c ∧
      ∃ E, cohort j.r j.h o E ∧ E ≤ p ∧ p ≤ E+12000000000*halfRead j.s := by
  obtain ⟨one,half,next⟩ := sizes j
  obtain ⟨w,az⟩ := exists_add_of_le (show 603*halfRead j.s ≤ p by
    rify at old half one ⊢; linarith only [old,half,one,NNReal.coe_nonneg b])
  rw [add_comm _ w] at az
  have old' : b+12000000000*halfRead j.s < w := by
    rify at old az half one ⊢; linarith only [old,az,half,one]
  obtain ⟨l,t,left,mid,live⟩ : ∃ l t, w ≤ t ∧ t ≤ w+600*(j.s.Q:Time)*j.s.high ∧ belonging j.A o l t := by
    by_contra! no
    obtain ⟨k,n,low,high,owned⟩ := firstFrom (g:=g) (j:=j) here
      ((le_self_add.trans az.ge).trans (le_self_add.trans pT)) (.inr no)
    exact (not_lt_of_ge (low.trans (owner.2.2 k n high owned))) (le_self_add.trans_lt old')
  rw [mul_assoc] at mid
  change t ≤ w+600*halfRead j.s at mid
  have tp : t+3*halfRead j.s ≤ p := by rify at mid az ⊢; linarith only [mid,az]
  have tT : t ≤ T := (le_self_add.trans tp).trans (le_self_add.trans pT)
  have aged := old'.trans_le left
  have own : LastOwner (g:=g) j o x b t := ⟨owner.1,le_self_add.trans aged.le,fun n v q => owner.2.2 n v (q.trans tT)⟩
  have room : p ≤ t+603*halfRead j.s := az.le.trans (add_le_add_left left _)
  have dry₀ := dry_to before (le_self_add.trans tp)
  have last : ∃ E, cohort j.r j.h o E ∧ E ≤ p ∧ p ≤ E+12000000000*halfRead j.s := by
    obtain ⟨r,er⟩ := exists_add_of_le (show 11000000000*halfRead j.s ≤ t by
      rify at aged half one ⊢; linarith only [aged,half,one,NNReal.coe_nonneg b])
    rw [add_comm] at er
    obtain ⟨h,⟨rh,hr⟩,_,rows⟩ := Home.slot init dry₀ live own (r:=r) (by
        rcases base with h|h
        · rw [h]; rify at er aged half one ⊢; linarith only [er,aged,half,one,NNReal.coe_nonneg b]
        · rify at h er room next half one ⊢; linarith only [h,er,room,next,half,one])
      (by rify at er aged half one ⊢; linarith only [er,aged,half,one]) er.ge
    exact ⟨h,rows h ⟨tsub_le_self,le_rfl⟩,by rify at hr er tp half one ⊢; linarith only [hr,er,tp,half,one],
      by rify at rh er room half one ⊢; linarith only [rh,er,room,half,one]⟩
  obtain ⟨d,ad,rest⟩ : ∃ d, a ≤ d ∧ (d = 0 ∨ d+j.s.next.high = p) := by
    rcases base with h|h
    · exact ⟨0,h.le,.inl rfl⟩
    obtain ⟨d,eq⟩ := exists_add_of_le (le_add_self.trans h)
    rw [add_comm] at eq
    exact ⟨d,le_of_add_le_add_right (h.trans eq.le),.inr eq.symm⟩
  have dry := dry_from dry₀ ad
  by_cases long : d+j.s.next.high ≤ t+10000000000000000000000*halfRead j.s
  · obtain ⟨c,bc,_,ct,tc,got⟩ := base_dry init dry live own aged (by
      rcases rest with h|h
      · rw [h]
        have := aged
        by_cases big : 13000000000*halfRead j.s ≤ t
        · rify at big half one ⊢; linarith only [big,half,one]
        rw [h] at long
        rify at big long next half one; linarith only [big,long,next,half,one]
      · rify at h room next half one ⊢; linarith only [h,room,next,half,one]) long
    exact ⟨c,bc,ct.trans_le (le_self_add.trans tp),by rify at tc room ⊢; linarith only [tc,room],got,last⟩
  have zero : d = 0 := rest.resolve_right (fun h => long (by
    rw [h]; rify at room half one ⊢; linarith only [room,half,one]))
  rw [zero] at dry long
  have birth := no_first init dry own.2.1 own.1.1
  obtain ⟨r,er⟩ := exists_add_of_le (show 11000000000*halfRead j.s ≤ t by
    rify at aged half one ⊢; linarith only [aged,half,one,NNReal.coe_nonneg b])
  rw [add_comm] at er
  obtain ⟨h,⟨rh,hr⟩,_,rows⟩ := Home.slot init dry live own (r:=r)
    (by rify at er aged birth half one ⊢; linarith only [er,aged,birth,half,one])
    (by rify at er aged half one ⊢; linarith only [er,aged,half,one]) er.ge
  have ht : h ≤ t := by rify at hr er half one ⊢; linarith only [hr,er,half,one]
  have bh : b+1203*halfRead j.s ≤ h := by rify at rh er aged half one ⊢; linarith only [rh,er,aged,half,one]
  obtain ⟨c,bc,ch,got,_⟩ := youngHome init dry
    (⟨own.1,le_self_add.trans bh,fun n v q => own.2.2 n v (q.trans ht)⟩ : LastOwner (g:=g) j o x b h)
    (by rify at birth half one ⊢; linarith only [birth,half,one]) bh ht (rows h ⟨tsub_le_self,le_rfl⟩)
  refine ⟨c,bc,ch.trans_le (ht.trans (le_self_add.trans tp)),?_,got,last⟩
  rify at long room bc half one ⊢; linarith only [long,room,bc,half,one,NNReal.coe_nonneg b]

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.base_before
