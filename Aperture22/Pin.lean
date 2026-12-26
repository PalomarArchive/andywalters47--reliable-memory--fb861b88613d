module

public import Cut22.Result
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

@[expose] public section

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15 Stage Stage.RecoveryWindow Stage.Chain
open scoped Classical ENNReal
noncomputable section
set_option autoImplicit false

def HitTwelve : Prop :=
  ∀ {p : Design} {d : ℝ} {j : Stage p d} (e : j.RecoveryWindow) {y z : ℤ} {t u : Time},
    hitAt j.s j.L j.h e.y e.a false y t →
    hitAt j.s j.L j.h e.y e.a false z u → |y-z| < 11*(j.s.B:ℤ)+2*((j.s.B:ℤ)/10)-(j.s.B:ℤ)/2

variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {k : ℕ}

theorem apart_left18 (span : HitTwelve) (far : 18 ≤ k) (struck : e.scar k) : e.Apart true := by
  intro z s hit
  obtain ⟨y,u,at',loc⟩ := struck
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have near := span e at' hit
  have wide : 18*(j.s.B:ℤ) ≤ (k:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  rw [Ten.in_I] at loc
  unfold Nineteen.place at loc
  rw [abs_lt] at near
  simp only [ite_true] at loc ⊢
  omega

theorem apart_right18 (span : HitTwelve) (far : k+19 ≤ j.s.Q) (struck : e.scar k) : e.Apart false := by
  intro z s hit
  obtain ⟨y,u,at',loc⟩ := struck
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have near := span e at' hit
  have wide : ((k:ℤ)+19)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  rw [Ten.in_I] at loc
  unfold Nineteen.place at loc
  rw [abs_lt] at near
  rw [add_mul] at wide
  simp only [ite_true,Bool.false_eq_true,ite_false] at loc ⊢
  omega


theorem span_of_inlet (span : HitTwelve) {r : Rims j.s} (h : Inlet e r) :
    r.length ≤ 18 := by
  obtain ⟨u,t,A,L⟩ := h.first
  obtain ⟨z,w,D,R⟩ := h.last
  have close := span e A D
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  unfold Rims.length
  by_contra! wide
  have gap : (r.L:ℤ)*j.s.B+18*j.s.B ≤ ((↑(r.R-1):ℤ)*j.s.B) := by
    rw [←add_mul]
    exact mul_le_mul_of_nonneg_right (by omega) pos.le
  rw [abs_lt] at close
  simp only [Ten.in_I,ite_true,Nineteen.place] at L R
  omega

def Last18 (e : j.RecoveryWindow) : Prop :=
  (∀ k < j.s.Q, e.scar k → k < 18) ∨ ∀ k < j.s.Q, e.scar k → j.s.Q ≤ k+18

theorem small_end (span : HitTwelve) (near : ¬ (e.Apart true ∧ e.Apart false)) :
    Last18 e := by
  by_contra miss
  unfold Last18 at miss
  push Not at miss
  obtain ⟨⟨l,_,L,f⟩,⟨r,_,R,g⟩⟩ := miss
  exact near ⟨apart_left18 span f L,apart_right18 span (by omega) R⟩

def LateSnap18 : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r →
      offEnds e → ¬e.lit v → ∀ r', Inlet e r' → r'.length ≤ 18 → e.planted r' a (lastDate j v) →
        Spread.late e v → ∃ T : Finset Time, T.card ≤ 2 ∧ e.SnapFacts r' v T

def Direct18 : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r → nearTipL e → ¬e.lit v →
      brink e → ∃ r' : Rims j.s, e.Verge r' ∧ ∃ n < 1000, e.Still r' a v n ∧
        (Last18 e → ¬(e.Apart true ∧ e.Apart false) → e.EndPulse r' (slot j v n+3700*j.s.high) (slot j v (n+1)+3700*j.s.high)) ∧
        ¬j.RimLate e.y (slot j v n+3700*j.s.high) (slot j v (n+1)+3700*j.s.high)


theorem span_to_tip (span : HitTwelve) (late : LateSnap18) (tip : Direct18) :
    ReachWithoutCore → FreshEnds → TipOrLate := by
  apply clipped_to_tip
  · intro g j init e req i v a b r rem off dark rim inlet
    exact late g j init e req rem off dark rim inlet (span_of_inlet span inlet)
  · intro g j init e req i v a b r rem side dark near
    obtain ⟨rim,verge,n,ok,still,pulse,late'⟩ := tip g j init e req rem side dark near
    exact ⟨rim,verge,n,ok,still,fun close => pulse (small_end span close) close,late'⟩

end
end Gacs.Paper.Frontier.GTargets
