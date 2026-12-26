module

public import Gacs.Paper.Frontier.HueBarrier

/-! §21.12, after Lemma 21.7. A wrong row is wider than the padded hole.
`Outside` is the space-time colour boundary up to the upper start. It is a
hypothesis here, and nothing below reads the germ rules. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Splice
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open SelfOrg Control FirstHue
open scoped Control
open Nineteen

/-- Outside a hole of the size given at `start n`, padded by at most a quarter of
an upper body, every cell present before `start (n+1)` has the message colour. -/
def Outside {p : Design} {δ : ℝ} (R : Rise p δ) : Prop :=
  ∃ l h P : ℤ, 3*(h-l) < Lift21.big p.plan R.n ∧ 4*P ≤ Lift21.big p.plan R.n ∧
    ∀ y, |y-R.x| ≤ 204*Lift21.big p.plan R.n → ∀ v : Time, byStart R v →
      (lower R).present y v →
      (y+P ≤ l ∨ h+P ≤ y) →
      (lower R).hue ((lower R).h y v) = R.m.msg 0

theorem barrier_of_outside {p : Design} {δ : ℝ} (R : Rise p δ)
    (outside : Outside R) : Barrier R := by
  obtain ⟨l,h,P,narrow,slim,clear⟩ := outside
  intro o v u d near date studio
  have marks := studio.live u ⟨studio.inside.le,le_rfl⟩
  have wide : 100 ≤ (lower R).s.Q := by have := (stages (lower R).s).1; omega
  have size : (Lift21.big p.plan R.n:ℤ) = (lower R).s.Q*((lower R).s.B:ℤ) := by
    exact_mod_cast (limits (lower R).s).1
  have pos : 0 < ((lower R).s.B:ℤ) := by
    exact_mod_cast (scales_pos p.plan.large R.n).1
  have ends (i : ℕ) (site : i < (lower R).s.Q)
      (off : pitch (lower R) o i+P ≤ l ∨ h+P ≤ pitch (lower R) o i) : d = R.m.msg 0 := by
    obtain ⟨mature,_,color⟩ := marks i site
    have on : (lower R).present (pitch (lower R) o i) u :=
      (p.present _ _).mpr mature.1.1
    refine color.symm.trans (clear _ ?_ u date on off)
    have hi : (i:ℤ)*((lower R).s.B:ℤ) ≤ Lift21.big p.plan R.n := by
      rw [size]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast site.le) pos.le
    have lo : 0 ≤ (i:ℤ)*((lower R).s.B:ℤ) := by positivity
    change |o-R.x| ≤ 198*Lift21.big p.plan R.n at near
    change |o+i*((lower R).s.B:ℤ)-R.x| ≤ _
    rw [abs_le] at near ⊢
    omega
  by_cases left : o+P ≤ l
  · refine ends 0 (by omega) (.inl ?_)
    change o+((0:ℕ):ℤ)*((lower R).s.B:ℤ)+_ ≤ l
    simpa using left
  refine ends ((lower R).s.Q-1) (by omega) (.inr ?_)
  change _ ≤ o+(((lower R).s.Q-1:ℕ):ℤ)*((lower R).s.B:ℤ)
  rw [Nat.cast_sub (by omega),Nat.cast_one,sub_mul,one_mul,←size]
  have room : 100*((lower R).s.B:ℤ) ≤ Lift21.big p.plan R.n := by
    rw [size]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast wide) pos.le
  omega

#print axioms barrier_of_outside
end
end Gacs.Paper.Frontier.Cradle.Splice
