module

public import Gacs.Paper.S14.Outward

/-! Pay for the time of the 14.12–13 sweeps from
the p₁-delay March of 13.3. Freeze is allowed.
Intervening Heal-sync or Finish writes are not
covered by this projection. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)

variable {s : Level} {S D : Type}

def ageMeter (x : Cell s) (w : Counter p₁) :=
  p₁*x.age.val + if w.val = 0 then 0 else p₁-w.val

/-- A partially used timer contributes at most
p₁−1 to the meter, even starting at a corrupt zero. -/
theorem age_range (x : Cell s) (w : Counter p₁) :
    p₁*x.age.val ≤ ageMeter x w ∧ ageMeter x w < p₁*x.age.val+p₁ := by
  have p : 0 < p₁ := by decide
  unfold ageMeter; split <;> omega

/-- A single iteration of March can increase this
count by at most one. A blocked increment does not
increase it faster. -/
theorem one_march (u : Input (Cell s)) (w : Counter p₁) :
    ageMeter (march u w).1 (march u w).2 ≤ ageMeter u.center w + 1 := by
  by_cases h : (march u w).1 = u.center
  · rw [h]
    change ageMeter u.center (waitStep true w).2 ≤ _
    have p := w.isLt
    simp only [ageMeter,waitStep,Bool.not_true,Bool.false_or,decide_eq_true_eq,loaded]
    split_ifs <;> simp <;> omega
  have b := (moves _ _).mp h
  have y := (fires w).mpr b.1
  have g := reload y
  simp only [march,y,b.2,and_self,ite_true,g,ageMeter,loaded,(plus_age b.2.2.1).1,b.1]
  norm_num [p₁,p₀]
  omega

variable (a : Reading s S D) (i : ℤ) (c : S → Counter p₁)

def meterAt (t : Time) := ageMeter (output a i t).toCell (c (a.h (site a i) t))

def onlyMarch :=
  ∀ u v, a.start < v → v ≤ a.stop → switch a.h (site a i) u →
    Seven.nextSwitch a.h (site a i) u v →
    ∃ b : Input (Cell s), b.center = (output a i u).toCell ∧
      let y := march b (c (a.h (site a i) u))
      (output a i v).age = y.1.age ∧ c (a.h (site a i) v) = y.2

/-- The age and timer projections alone entail
the meter inequality on actual switches, without
presuming any regular phase of the timer. -/
theorem switch_meter (q : onlyMarch a i c)
    (u v : Time) (h : a.start < v) (z : v ≤ a.stop) (f : switch a.h (site a i) u)
    (g : Seven.nextSwitch a.h (site a i) u v) :
    meterAt a i c v ≤ meterAt a i c u + 1 := by
  obtain ⟨b,e,t,w⟩ := q _ _ h z f g
  have d := one_march b (c (a.h (site a i) u))
  simp only [meterAt,ageMeter,w,t]
  rw [← e]
  exact d

end
end Gacs.Paper.Fourteen
