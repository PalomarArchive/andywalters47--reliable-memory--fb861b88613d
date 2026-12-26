module

public import Gacs.Paper.S14.LocalAge

/-! The p.135 G-size assignment. Locate the
crossing of the last computation age by March,
so a repeated age does not perform multiple writes.
Stage-end remains the one set at the stage start. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level}

def records (x : Sprout s) (y : Age s) :=
  x.kind = .germ ∧ y.val = x.age.val+1 ∧
    y.val = x.stageStart.val + (x.stageEnd.val-x.stageStart.val)/10

def recordSize (x : Sprout s) (y : Age s) :=
  if records x y then report x.ends else x.size

/-- No repeated call at the same age commits a
size. If the size is still the initial size of the
stage, a successful write requires a computation
read, before the growth portion. -/
theorem commit_once (x : Sprout s) (y : Age s) :
    (x.age = y → recordSize x y = x.size) ∧
    (x.stageEnd = stageUntil x.stageStart x.size → records x y → ¬gGrowing x.toCell) := by
  constructor
  · rintro rfl
    simp [recordSize,records]
  · rintro s' ⟨_,a,b⟩ h
    rw [s'] at b
    simp only [stageUntil,Nat.add_sub_cancel_left] at b
    have := h.1
    omega

/-- On a fixed stage, the crossing age is unique
regardless of changes to the G-size field. In a
run of unit advances it occurs at most once. -/
theorem fixed_crossing (x z : Sprout s) (y w : Age s) (t : x.stageStart = z.stageStart)
    (p : x.stageEnd = z.stageEnd) (a : records x y) (b : records z w) :
    x.age = z.age ∧ y = w := by
  have k := a.2.2
  rw [t,p,← b.2.2] at k
  exact ⟨Fin.ext (Nat.succ.inj (a.2.1.symm.trans (k.trans b.2.1))),Fin.ext k⟩

/-- The recorded size, at any site's actual
crossing after the two passes have been paid for,
is exactly the current cardinality. -/
theorem commit {S D : Type} {a : Reading s S D} (k : Computing a)
    (c : chosen a) (i : ℤ) (l : i ∈ block a) {t : Time} (y : Age s)
    (pay : a.start + 4*(report a.e).val*a.M.P.upper ≤ t)
    (t₁ : t ≤ a.stop) (g : records (output a i t) y) :
    recordSize (output a i t) y = report a.e ∧
    ((recordSize (output a i t) y).val:ℤ) = population a.e := by
  have v := agreement k c l pay t₁
  rw [recordSize,ite_eq_left g,v.2.1]
  exact ⟨rfl,(reported a.e k.cover).1⟩

/-- Replacing the size can shift the growth-age
test itself. If size at most doubled, every age
in the middle three fifths of the original stage
still qualifies for both tests. -/
theorem scheduled_window (x : Sprout s) (r : Time) (n : GSize s)
    (ratio : r ≤ 3/2) (room : 75*(p₂+1) ≤ s.plan.R)
    (d : centerDist x.toCell ≤ x.size.val)
    (m : x.stageEnd = stageUntil x.stageStart n) (z : x.size.val ≤ 2*n.val)
    (l : 10*x.stageStart.val + 2*(s.plan.R*n.val) ≤ 10*x.age.val)
    (u : 10*x.age.val < 10*x.stageStart.val + 8*(s.plan.R*n.val)) :
    pushWindow x r ∧ yieldWindow x r := by
  have q := Nat.mul_le_mul_left s.plan.R z
  rw [show s.plan.R*(2*n.val) = 2*(s.plan.R*n.val) by ring] at q
  have g : x.stageEnd.val = x.stageStart.val + s.plan.R*n.val := by rw [m]; rfl
  apply common_window x r ratio room d
  · unfold gGrowing
    omega
  · omega

end
end Gacs.Paper.Fourteen
