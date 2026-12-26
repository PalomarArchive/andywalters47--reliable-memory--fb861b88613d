module

public import Gacs.Paper.Frontier.HueEdge
public import Gacs.Paper.Frontier.Race
public import Gacs.Paper.Frontier.Prelude
public import Gacs.Paper.Frontier.Signal
public import Gacs.Paper.Frontier.Sender

/-! §§20.6, 21.3, 21.12. The strip outside the initial hole stays covered, whatever
the colours are, so no birth there is isolated. Only the fresh first births are
used, and no open field. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Splice
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open SelfOrg Control FirstHue
open scoped Control
variable {p : Design} {δ : ℝ}

/-- §21.3 on one stage, from its fresh first births alone. -/
theorem replenished (j : Stage p δ) (r : j.startBirth) :
    replenish (SelfOrg.shown p.orbit) j.w j.n :=
  Stage.supply
    (fun _ c => c.keeps (c.pending r) (c.paid_birth r) c.source_guard)
    (fun _ c t =>
      c.first_of_launch (c.after_two r) (c.after_early r) (c.keeps (c.pending r) (c.paid_birth r) c.source_guard)
        t (c.launches (c.pending r) (c.paid_birth r) c.source_guard (c.after_early r) t))
    (fun _ c t =>
      c.second_of_launch (c.after_two r) (c.after_early r) (c.keeps (c.pending r) (c.paid_birth r) c.source_guard)
        t (c.launches (c.pending r) (c.paid_birth r) c.source_guard (c.after_early r) t)
        (c.repeats (c.pending r) (c.paid_birth r) c.source_guard t))

/-- A place outside the hole has an occupied cell within three widths at every
date from `start n` to `start (n+1)`. -/
theorem covered (R : Rise p δ) (init : (lower R).startBirth) {l h y : ℤ} {t : Time}
    (strip : StartStrip R l h) (near : |y-R.x| ≤ 240*Lift21.big p.plan R.n)
    (off : y+(B p.plan.R R.n:ℤ) ≤ l ∨ h ≤ y)
    (after : (start p.plan R.n:Time) ≤ t) (date : byStart R t) :
    ∃ z, |z-y| < 3*(B p.plan.R R.n:ℤ) ∧ (lower R).present z t := by
  have wide : 23*B p.plan.R R.n ≤ B p.plan.R (R.n+1) := (Eleven.step p.plan.large R.n).bigW
  have pos : 0 < B p.plan.R R.n := (scales_pos p.plan.large R.n).1
  have near' := near
  unfold Lift21.big at near'
  rw [abs_le] at near'
  have blue := strip y (by
    change R.x-Lift21.guard*(B p.plan.R (R.n+1):ℤ) ≤ y
    norm_num [Lift21.guard,C₂,Twelve.span₀]
    omega) (by
    change y+(B p.plan.R R.n:ℤ) ≤ R.x+(Lift21.guard+2:ℤ)*B p.plan.R (R.n+1)
    norm_num [Lift21.guard,C₂,Twelve.span₀]
    omega) off
  have safe : SelfOrg.safe (lower R).w (lower R).n y (start p.plan R.n) t
      (9*B p.plan.R (lower R).n) := by
    intro z dist v high _
    change |z-y| ≤ 9*(B p.plan.R R.n:ℤ) at dist
    rw [abs_le] at dist
    have long : Eleven.upper p.plan.R R.n ≤ Eleven.upper p.plan.R (R.n+1) :=
      Nat.le_mul_of_pos_right _ (by have := large_factors p.plan.large R.n; omega)
    apply R.localInput.clean z _ _ v _ _
    · change R.x-Lift21.guard*(B p.plan.R (R.n+1):ℤ) ≤ z
      norm_num [Lift21.guard,C₂,Twelve.span₀]
      omega
    · change z < R.x+(Lift21.guard+2:ℤ)*B p.plan.R (R.n+1)
      norm_num [Lift21.guard,C₂,Twelve.span₀]
      omega
    · simp only [Lift21.endDate,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
      exact high.trans (add_le_add date (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr long) zero_le))
    exact (show (Lift21.endDate p.plan R.n:Time) <
      Lift21.Ysize p.plan R.n*(Eleven.upper p.plan.R R.n:Time) by
        exact_mod_cast Time19.Chase.paidToZero p.plan R.n).trans_le le_add_self
  have stays := SelfOrg.persistent (lower R).w (lower R).n p.orbit (lower R).ok.1
    (replenished (lower R) init) after safe (controlled _ _ _ _ blue.1)
  obtain ⟨z,d,close,seen⟩ := stays.1
  exact ⟨z,close,((lower R).display.mp seen).1⟩

/-- So no birth outside the hole is isolated. -/
theorem not_isolated (R : Rise p δ) (init : (lower R).startBirth) {l h y : ℤ} {u : Time}
    (strip : StartStrip R l h) (near : |y-R.x| ≤ 240*Lift21.big p.plan R.n)
    (off : y+(B p.plan.R R.n:ℤ) ≤ l ∨ h ≤ y)
    (after : (start p.plan R.n:Time) < u) (date : byStart R u) :
    ¬Ten.isolatedBefore (lower R).M.L (lower R).M.B (lower R).h y u := by
  rintro ⟨r,ru,alone⟩
  obtain ⟨t,low,tu⟩ := exists_between (max_lt ru after)
  obtain ⟨z,close,on⟩ := covered R init strip near off ((le_max_right _ _).trans low.le)
    (tu.le.trans date)
  have cut := alone t ((le_max_left _ _).trans_lt low) tu z on
  have pos : 0 < (B p.plan.R R.n:ℤ) := by exact_mod_cast (scales_pos p.plan.large R.n).1
  rw [abs_lt] at close
  have here : max z (y-2*(B p.plan.R R.n:ℤ)) ∈
      Set.Ico (y-2*(B p.plan.R R.n:ℤ)) (y+3*(B p.plan.R R.n:ℤ)) := ⟨by omega,by omega⟩
  have body : max z (y-2*(B p.plan.R R.n:ℤ)) ∈ Set.Ico z (z+(B p.plan.R R.n:ℤ)) :=
    ⟨by omega,by omega⟩
  exact Set.disjoint_left.mp cut here body

/-- The source of a first wrong cell beyond the padded hole is a wrong occupied
cell exactly one width away, itself outside the correct strip. -/
theorem first_rim (R : Rise p δ) (init : (lower R).startBirth) {P l h z : ℤ} {u : Time}
    (strip : StartStrip R l h) (one : (B p.plan.R R.n:ℤ) ≤ P)
    (at' : z ∈ beyond R P l h) (after : (start p.plan R.n:Time) < u) (date : byStart R u)
    (here : (lower R).present z u)
    (past : ∀ w ∈ beyond R P l h, ∀ v < u, (lower R).present w v →
      (lower R).hue ((lower R).h w v) = R.m.msg 0)
    (bad : (lower R).hue ((lower R).h z u) ≠ R.m.msg 0) :
    ∃ j, Ten.shift z j (lower R).M.B ∉ beyond R P l h ∧ ∃ v < u,
      (lower R).present (Ten.shift z j (lower R).M.B) v ∧
      (lower R).hue ((lower R).h (Ten.shift z j (lower R).M.B) v) ≠ R.m.msg 0 := by
  rcases first_edge R at' after date here past bad with side | ⟨_,alone⟩
  · exact side
  refine (not_isolated R init strip at'.1 ?_ after date alone).elim
  have pos : 0 < (B p.plan.R R.n:ℤ) := by exact_mod_cast (scales_pos p.plan.large R.n).1
  rcases at'.2 with k | k
  · exact .inl (by omega)
  exact .inr (by omega)

#print axioms replenished
#print axioms covered
#print axioms first_rim
end
end Gacs.Paper.Frontier.Cradle.Splice
