module

public import Gacs.Paper.S17.LipEarly

/-! §17.2. Protect the actual final joint from the instant it forms. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}
namespace Chain
open RecoveryWindow
variable {r : Rims j.s} {dir : Bool} {n : ℕ} {u : Time}


/-- Once a real contact occurs within the emptied aperture
or at one of its two lips, the joint lasts. One observation
suffices even if the two installations overlap. -/
theorem StripOn.single_bond (g : StripOn j x r a b)
    (f : funded j.s) (lips : mature j x r a b)
    (gap : r.L < r.R) (before : r.L ≤ k+1) (after : k < r.R)
    (start : a ≤ t) (live : j.heldPair x t k)
    (later : t ≤ u) (stop : u ≤ b) :
    joint j.A x u k := by
  have lim := later.trans stop
  have same (w : Time) : j.contact (Seventeen.baseAt j.A x k) true w ↔
      joint j.A x w k := by
    unfold contact
    rw [forward_site]
    rfl
  apply (same u).mp
  have pair := (same t).mpr live.2.2
  have width := g.R
  rcases le_or_gt r.L k with inside|old
  · obtain ⟨p,ap,pt,warm,line⟩ := g.run inside after f start lim live.1
    have choice : ∃ z, z ≤ t ∧
        (z+2*j.s.high ≤ p ∨ j.FreshRun (Seventeen.baseAt j.A x (k+1)) z) ∧
        MemberRun j.A (Seventeen.baseAt j.A x (k+1)) z b := by
      rcases lt_or_ge (k+1) r.R with here|there
      · obtain ⟨z,_,zt,born,run⟩ := g.run before here f start lim live.2.1
        exact ⟨z,zt,.inr born,run⟩
      obtain ⟨z,za,run⟩ := lips (k+1) ⟨⟨by omega, .inr there⟩,.inr (by omega)⟩
      exact ⟨z,(le_self_add.trans za).trans start,.inl (za.trans ap.le),run⟩
    obtain ⟨z,zt,shape,run⟩ := choice
    refine grant_lock f (line.until (pt.trans later) stop) ?_ warm ?_ pt zt later pair
    · rw [forward_site];exact run.until (zt.trans later) stop
    rw [forward_site];exact shape
  obtain ⟨z,az,zt,born,run⟩ := g.run before (by omega) f start lim live.2.1
  obtain ⟨p,pa,line⟩ := lips k ⟨⟨by omega,.inl old⟩,.inl (by omega)⟩
  have pz := pa.trans az.le
  refine fresh_lock f (line.until ((le_self_add.trans pz).trans (zt.trans later)) stop)
    ?_ (le_self_add.trans pz) (.inl pz) ?_ ⟨zt,later⟩ pair
  · rw [forward_site];exact run.until (zt.trans later) stop
  rw [forward_site];exact born
end Chain
end Stage

end
end Gacs.Paper.Frontier
