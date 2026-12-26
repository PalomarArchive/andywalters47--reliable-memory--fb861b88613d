module

public import Gacs.Paper.Frontier.HueStep

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal Control
noncomputable section

namespace FirstHue
open Control Stage
set_option maxHeartbeats 820000
variable {p : Design} {δ : ℝ} {j : Stage p δ} {x y : ℤ} {t q : Time} {k : ℕ}

/-- Rewind the owner, not the observer. An actual pre-state in
the centre column is a full dwell older than the record now read.
The side inputs can have been sampled later. -/
theorem previous (init : j.startBirth)
    (guarded : ∀ v ≤ t, Fourteen.guard j.M j.h y v true)
    (on : j.present y t) (old : ¬Control.firstRead (j.data y t)) :
    ∃ r q, r+j.s.low ≤ t ∧ q ≤ t ∧ j.present y r ∧
      (j.inputAt y q).center.2 = j.data y r ∧ Follows (j.inputAt y q) (j.data y t) := by
  obtain ⟨v,early,sw,eq,_⟩ := Thirteen.latest j.ground.regular.right j.ground.regular.finite y t
  change j.h y t = j.h y v at eq
  unfold Stage.data at old ⊢
  change j.M.L.present (j.h y t) at on
  rw [eq] at on old ⊢
  have checked := guarded v early
  obtain ⟨r,stamp,next,present,delay,_⟩ := Stage.trace_old init checked sw on old
  obtain ⟨q,_,lag,_,seen,act⟩ := observation j.ok.2 j.ground.regular.right
    j.ground.regular.finite stamp next present checked
  refine ⟨r,q, delay.trans early, le_self_add.trans (lag.trans early),present,?_,j.physical _ _ _ act⟩
  change (j.cell (j.h y q)).2 = (j.cell (j.h y r)).2
  change j.h y q = j.h y r at seen
  rw [seen]

def cone (j : Stage p δ) (y : ℤ) (k : ℕ) (t : Time) :=
  ∀ z, |z-y| ≤ (k:ℤ) * j.M.B → ∀ v ≤ t, Fourteen.guard j.M j.h z v true

theorem cone.here (c : cone j y k t) : ∀ v ≤ t, Fourteen.guard j.M j.h y v true :=
  c _ (by simp; positivity)

theorem cone.slide (c : cone j y (k+1) t) (dist : |x-y| ≤ (j.M.B:ℤ))
    (date : q ≤ t) : cone j x k q := by
  intro z near v ve
  apply c z _ _ (ve.trans date)
  rw [Nat.cast_succ, add_mul,one_mul]
  exact (abs_sub_le z x y).trans (add_le_add near dist)

theorem before (d : t < ((k+1:ℕ):Time)*j.s.low)
    (earlier : q + j.s.low ≤ t) : q < (k:Time)*j.s.low := by
  rw [Nat.cast_succ,add_mul,one_mul] at d
  exact lt_of_add_lt_add_right (earlier.trans_lt d)

end FirstHue

end
end Gacs.Paper.Frontier
