module

public import Gacs.Paper.S13.Depth

/-! Algorithm 13.1. Treat the true link and its
availability as a local Boolean test. The measured
depth converges from any initial counts on a stable
segment, including under unequal read and write times. -/

@[expose] public section

namespace Gacs.Paper.Thirteen

open MeasureTheory Twelve
open scoped Classical ENNReal
noncomputable section

variable {k : ℕ} {D T : Time} {r : ℕ → Prop} {w : Time → ℕ → Depth}

/-- The local rule stores evidence of k+1 open
links exactly when its own link is open and the donor
reported at least k, up to the depth cap. -/
theorem watch_iff (p : Prop) (x : Depth) (l : k+1 < healSpan) :
    k+1 < (watch p x).val ↔ p ∧ k < x.val := by
  by_cases h : p
  · simp only [watch,ite_true,count,h,true_and]; omega
  · simp [watch,count,h,healSpan,delta]

def sees (D T : Time) (r : ℕ → Prop) (w : Time → ℕ → Depth) (i k : ℕ) :=
  ∀ j, i ≤ j → j < i+k → ∀ u t, u+D ≤ t → t ≤ T →
    ∃ v ∈ Set.Icc u t, w t j = watch (r j) (w v (j+1))

/-- Each further interval of length D makes one
more threshold exact, no matter what initial counts
are present. -/
theorem seen_iff {i : ℕ} (h : sees D T r w i k) (l : k < healSpan)
    {t : Time} (q : after D k ≤ t) (e : t ≤ T) :
    k < (w t i).val ↔ span r i k := by
  induction k generalizing i t with
  | zero =>
    have : 0 < (w t i).val := (w t i).property.1
    simp [this,span]
  | succ k ih =>
    rw [after_succ] at q
    obtain ⟨v,⟨a,b⟩,p⟩ := h i le_rfl (by omega) _ _ q e
    rw [p,watch_iff _ _ l,span_next]
    have h' : sees D T r w (i+1) k := fun j m n => h j (by omega) (by omega)
    rw [ih h' (by omega) a (b.trans e)]

/-- A full set of stable readings makes the measured
counter exactly the capped true depth. Only the next
max-depth minus one links have to remain fixed. -/
theorem watch_depth {s : Level} {c : ℕ → Cell s} {j : Bool} {i : ℕ}
    (links : ∀ u, r u → joins c j u)
    (h : sees D T r w i (healSpan-1)) {t : Time}
    (q : after D (healSpan-1) ≤ t) (e : t ≤ T) :
    (w t i).val = min healSpan (lengthFrom r i s.Q) := by
  have cut : ∀ k < healSpan, k < (w t i).val ↔ k < lengthFrom r i s.Q := by
    intro k a
    have h' : sees D T r w i k := fun z l u => h z l (by omega)
    rw [seen_iff h' a ((after_mono (by omega)).trans q) e,depth_spec links]
  have m := (w t i).property.2
  by_contra! b
  rcases lt_or_gt_of_ne b with l|g
  · have := cut (w t i).val (by omega)
    omega
  · have := cut (lengthFrom r i s.Q) (by omega)
    omega

/-- For sibling depth, the test in Watch-depth
reduces to checking the immediate pair and the end
address. It does not require reading a distant cell. -/
theorem shallow_test {s : Level} (c : ℕ → Cell s) (j : Bool) (i : ℕ) :
    lengthFrom (siblingsIn c j) i s.Q = 1 ↔
      ¬siblings (c i) (c (i+1)) j ∨ endCell j (c i).toHead := by
  have l : ∀ u, siblingsIn c j u → joins c j u := fun _ h => h.2
  rw [shallow l]
  by_cases e : siblings (c i) (c (i+1)) j
  · simp [deep_edge e,e]
  · simp [siblingsIn,e]

end
end Gacs.Paper.Thirteen
