module

public import Gacs.Paper.Lift21.Advance

/-! C ← 21.12. Keep the contact attained by the short spatial steps until the exact observation date, using E’s same persistence proof. -/

@[expose] public section

namespace Gacs.Paper.Lift21

open MeasureTheory Eleven SelfOrg
open scoped Classical ENNReal
noncomputable section

variable {b : Bottom} {c : ℝ} (m : Trial b c) (u : Orbit b)
    (n : ℕ) (x : ℤ) {w : Sample b}

/-- The paid lower guard supplies the upper safety hypothesis of
21.3 at every target, including the full earlier contact window.
Only marks surviving island deletion can matter upstairs. -/
theorem next_safe (e : LocalInput m u n x w) {y : ℤ} (k : inK b.plan n x y)
    {s : Time} (l : (start b.plan n:Time) ≤ s) :
    safe w (n+1) y s (start b.plan (n+1)) (9*big b.plan n) := by
  intro z d r a t hit
  have p : 0 < big b.plan n := by exact_mod_cast (scales_pos b.plan.large (n+1)).1
  have g : Ysize b.plan n * upper b.plan.R n =
      (C₂+(Twelve.span₀+2+6)+3)*upper b.plan.R (n+1) := by
    rw [Ysize,show upper b.plan.R (n+1) =
      upper b.plan.R n * hiFactor b.plan.R n from rfl]
    ring
  apply e.clean z _ _ r _ _ hit.1
  · rw [abs_le] at d
    unfold inK at k
    change x-guard*big b.plan n ≤ z
    norm_num [guard,C₂,Twelve.span₀]
    omega
  · rw [abs_le] at d
    unfold inK at k
    change z < x+(guard+2:ℤ)*big b.plan n
    norm_num [guard,C₂,Twelve.span₀]
    omega
  · simpa only [endDate,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using a
  · have t' := l.trans_lt t
    rw [← Nat.cast_mul,g,endDate,start_next,← NNReal.coe_lt_coe]
    rw [← NNReal.coe_lt_coe] at t'
    norm_num [look,C₂,Twelve.span₀] at t' ⊢
    linarith

/-- Once a real upper body appears, the local 21.5 advances and
the very same 21.3 persistence law used by B give the occupancy
part of color control at the end date. -/
theorem control_end (e : LocalInput m u n x w)
    (p : replenish (shown u) w (n+1)) (h : oneBody u w n x)
    (a : arrived u w n x) {y : ℤ} (k : inK b.plan n x y) :
    control (shown u) w (n+1) y (start b.plan (n+1)) := by
  obtain ⟨_,l,r,t⟩ := crossed u w n x h a k
  exact persistent w (n+1) u e.next.1 p r (next_safe m u n x e k l)
    (occupied_controls _ _ _ _ t)

end
end Gacs.Paper.Lift21
