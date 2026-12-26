module

public import Gacs.Paper.S17.FinalService
public import Gacs.Paper.Gap15.CycleRun

/-! §17.2 → §20.2. The two shoulders form an odd span. Quantify
the *relative* age error a failed crossing would need on an
arrived clock wave. No claim about arbitrary prehistories. -/

@[expose] public section

namespace Gacs.Paper
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Seventeen.Turn
variable {s : Level} {x y : ℤ} {n : ℕ}

/-- Both first March signals have arrived and both sites have
completed the same number of periods. The premise explicitly
excludes the first flat zero-time stretch and a divided period. -/
def arrivedTogether (s : Level) (x y : ℤ) (n : ℕ) :=
  65*dist s x ≤ n ∧ 65*dist s y ≤ n ∧
  laps (dist s x) n / s.U = laps (dist s y) n / s.U

/-- A pair of observed ages can carry an arbitrary common shift.
Measure the part of the shift that differs between them. -/
def bias (s : Level) (x y : ℤ) (n l r : ℕ) :=
  ((l:ℤ)-clockAt s x n)-((r:ℤ)-clockAt s y n)

/-- On the actual count-down schedule, pitches 41 apart have
heights differing by one. At most 20 extra relative advances in
either direction still fit the 41 links of §17.2. -/
theorem span41 {l r z : ℕ} (far : y = x+41)
    (h : arrivedTogether s x y n)
    (pay : |bias s x y n l r| ≤ z) :
    |(2*(l:ℤ)+|x-center s|)-(2*(r:ℤ)+|y-center s|)| ≤ 2*(z:ℤ)+1 := by
  obtain ⟨a,b,q⟩ := h
  have c := Nat.mod_add_div (laps (dist s x) n) s.U
  have d := Nat.mod_add_div (laps (dist s y) n) s.U
  rw [q] at c
  simp only [bias,clockAt] at pay
  have hh : |(2*(laps (dist s x) n:ℤ)+|x-center s|)-
      (2*(laps (dist s y) n:ℤ)+|y-center s|)| ≤ 1 := by
    clear c d q pay
    subst y
    unfold laps
    unfold dist at *
    rw [abs_le,←Int.natCast_natAbs,←Int.natCast_natAbs]
    omega
  rw [abs_le] at hh pay ⊢
  omega


end Seventeen.Turn
namespace Frontier.Stage
open Gap15 Turn
variable {p : Design} {η : ℝ} {j : Stage p η} {x : ℤ} {k i : ℕ}
  {a b v : Time}

namespace Chain
open RecoveryWindow

/-- Relative displacement is measured on the two tested shoulders.
No assumption is made on the time of the last crossing or on either
individual elapsed age. -/
def offsetAt (j : Stage p η) (x : ℤ) (k : ℕ) (u : Time) (n : ℕ) :=
  let row := plate j x u
  bias j.s (k-20:ℕ) (k+21:ℕ) n
    (row (k-20)).age.on (row (k+21)).age.on

/-- A persistent disputed link after the grant fronts have met
requires over twenty steps of relative displacement from *every*
arrived, same-period profile, regardless of the phase chosen. -/
theorem Duel.shifted (q : Duel j x k a b) (n : ℕ)
    (h : arrivedTogether j.s (k-20:ℕ) (k+21:ℕ) n) :
    20 < |offsetAt j x k (a+2773*j.s.high) n| := by
  have l := q.L
  have r := q.R
  have time : a+2773*j.s.high ∈ Set.Icc a b :=
    ⟨le_self_add,le_trans
      (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num : (2773:Time) ≤ 3119)
        zero_le) _) q.period⟩
  have full := q.sample
  dsimp only [axis,Seventeen.height,centerDist] at full
  rw [q.pos _ time (k-20) (by omega),q.pos _ time (k+21) (by omega)] at full
  by_contra! e
  change |bias j.s (k-20:ℕ) (k+21:ℕ) n _ _| ≤ (20:ℕ) at e
  have cost := span41 (by omega) h e
  norm_num at cost
  exact full.not_ge cost

end Chain
namespace RecoveryWindow.Urgent
open Chain
variable {e : j.RecoveryWindow} {r : Rims j.s} (q : e.Urgent i v a b)
include q

/-- The actual §20.2 two-dwell conclusion on a cleared interior scar
requires only the relative displacement bound on its tested shoulders.
The histories placing the old lips, clearing the opening, and limiting
the displacement remain explicit inputs. -/
theorem lit_of_bias (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
    (shape : e.Rising r v b)
    (held : e.planted r a (v+51458*j.s.high))
    (empty : ∀ n, r.L ≤ n → n < r.R →
      ¬member j.A (Seventeen.baseAt j.A e.y n) (v+51190*j.s.high))
    (clock : let d := rounds j.A (purged j.A (v+45490*j.s.high)) r.length
      ∀ k, r.L ≤ k+1 → k < r.R →
      Duel j e.y k d (j.observeAt (v+45490*j.s.high) r) →
        ∃ n, arrivedTogether j.s (k-20:ℕ) (k+21:ℕ) n ∧
          |offsetAt j e.y k (d+2773*j.s.high) n| ≤ 20) :
    e.lit v := by
  by_contra miss
  obtain ⟨k,lo,hi,g⟩ := q.final_duel f init big shape held empty miss
  obtain ⟨n,h,near⟩ := clock k lo hi g
  exact near.not_gt (g.shifted n h)

end RecoveryWindow.Urgent
end Frontier.Stage
end
end Gacs.Paper
