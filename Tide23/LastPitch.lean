module

public import Centre22.Result
public import Gacs.Paper.Gap15.TwoInspections
public import Gacs.Paper.Gap15.TwoCollars

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gap15 Seventeen.Locus
open Stage WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {e : j.New}
  {a c t : Time} {o y : ℤ} {k i : ℕ} {d : Bool}

/-- A single incompatible pitch in the earlier body prevents even a
return via a late repair on the inner ray. -/
theorem last_pitch
    (ready : 2*j.s.high ≤ a) (room : a+100000000000*j.s.high ≤ c)
    (before : c+3*halfRead j.s ≤ e.v) (span : e.v ≤ a+reachSpan j.s)
    (site : i < j.s.Q) (edge : Outer j.s y (Nineteen.place j.s y i) d)
    (pre : ∀ p, 25*|p-Nineteen.place j.s y i| ≤ (j.s.next.B:ℤ) → Quiet j.s j.L j.h p a c)
    (single : ∀ p q, 25*|p-Nineteen.place j.s y i| ≤ (j.s.next.B:ℤ) →
      25*|q-Nineteen.place j.s y i| ≤ (j.s.next.B:ℤ) →
      ¬Quiet j.s j.L j.h p a e.v → ¬Quiet j.s j.L j.h q a e.v →
      |p-q| ≤ 28*(j.s.B:ℤ))
    (diff : o ≠ y) (near : |Nineteen.place j.s o k-Nineteen.place j.s y i| < (j.s.B:ℤ))
    (residue : ∀ u ∈ Set.Icc a c, atIndex j.r j.h o k u)
    (late : e.v ≤ t+halfRead j.s) (tv : t < e.v) :
    ¬standing j.r j.h y t := by
  rintro ⟨_,_,_,v,⟨vt,recent,cand,_⟩,_⟩
  rw [two_halves] at recent
  have cv : c ≤ v := by rify at before recent late ⊢; linarith only [before,recent,late]
  let Y := Locus.ray j.s (Nineteen.place j.s y i) d
  have inRange {n : ℕ} (mn : n ≤ 312) :
      25*|Y.place n-Nineteen.place j.s y i| ≤ (j.s.next.B:ℤ) := by
    exact inspect (n:=n) (by have := reach_modulus j.s;omega) (ray_distance _ _ _ _).le
  have band : InspectionBand j.r j.h y i d a c v := by
    refine ⟨ready,room,cv,(vt.trans tv.le).trans span,site,cand.2.2,edge,pre,?_⟩
    by_cases clean : ∀ k ≤ 120, Quiet j.s j.L j.h (Y.place k) a e.v
    · refine ⟨0,by decide,fun n hn => ?_⟩
      change Quiet j.s j.L j.h (Y.place (0+n)) a v
      rw [zero_add]
      exact (clean n hn).inside le_rfl (vt.trans tv.le)
    push Not at clean
    obtain ⟨m,hm,bad⟩ := clean
    refine ⟨6,le_rfl,fun n hn => ?_⟩
    suffices Quiet j.s j.L j.h (Y.place (192+n)) a e.v from this.inside le_rfl (vt.trans tv.le)
    by_contra fail
    have l := single _ _ (inRange (n:=m) (by omega)) (inRange (n:=192+n) (by omega)) bad fail
    have small : (m:ℤ)*j.s.B ≤ 120*(j.s.B:ℤ) := by gcongr; omega
    have large : (192:ℤ)*j.s.B ≤ ((192+n:ℕ):ℤ)*j.s.B := by gcongr; omega
    have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
    cases d <;> simp only [Y,Locus.ray,sign,Bool.false_eq_true,ite_false,ite_true,
      mul_one,mul_neg_one,neg_mul,abs_le] at l <;> omega
  have pos := Damage.positive j.s
  have past : a+j.s.high < a+2*j.s.high := by rw [two_mul]; exact add_lt_add_right (lt_add_of_pos_right _ pos) _
  have wait : a+2*j.s.high+170000*j.s.high ≤ a+30000000000*j.s.high := by
    rw [add_assoc,←add_mul];gcongr;norm_num
  have enough : a+30000000000*j.s.high ≤ c := (add_le_add_right
    (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans room
  obtain ⟨u,lo,hi,mem,_⟩ := j.recover_at (Ridge.Sprout.funds j) band past wait
    (clash j.ok.1.1 diff near (residue _ ⟨le_self_add,le_self_add.trans (wait.trans enough)⟩))
  exact clash j.ok.1.1 diff near (residue _ ⟨le_self_add.trans lo,hi⟩)
    (present_member (c:=j.c) (M:=j.M) rfl mem j.ground site)
end
end Gacs.Paper.Frontier.Cradle.Glass
