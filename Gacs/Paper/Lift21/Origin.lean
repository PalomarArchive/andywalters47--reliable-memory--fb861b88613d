module

public import Gacs.Paper.Lift21.Epoch

/-! C ← 21.7. Keep the origin and maturity claims as explicit obligations of D. Rule out boundary and exceptional origins by the margins actually earned in the induction. -/

@[expose] public section

namespace Gacs.Paper.Lift21

open MeasureTheory Eleven SelfOrg
open scoped Classical ENNReal
noncomputable section

open Strong (Word)
variable {b : Bottom} {c : ℝ} (m : Trial b c) (u : Orbit b) (w : Sample b)
    (n : ℕ) (x lo hi : ℤ)

def outsideGap {b : Bottom} (n : ℕ) (x lo hi y : ℤ) :=
  left b.plan n x ≤ y ∧ y+B b.plan.R n ≤ right b.plan n x ∧
    (y+(B b.plan.R n:ℤ) ≤ lo ∨ hi ≤ y)

/-- Backward alternatives in 21.7 and 21.12. A represented color
comes from an actual lower letter, a boundary entrant, or a run
of conflicting germs that reaches at least a third of a body.
A later transmission must identify a previous visible parent.
The index counts full lower dwells of the upper level. -/
inductive Trace : ℕ → ℤ → Time → Paint → Prop
  | localRoot {z t d y r q} (begin : (start b.plan n:Time) ≤ t)
      (site : outsideGap (b := b) n x lo hi y)
      (read : across b.plan n y r)
      (letter : see (shown u) n w r (start b.plan n) = some q)
      (same : q.color = d.color) : Trace 0 z t d
  | boundary {z t d y} (begin : (start b.plan n:Time) ≤ t)
      (edge : y < left b.plan n x ∨ right b.plan n x ≤ y)
      (entry : |z-y| ≤ 2*big b.plan n) : Trace 0 z t d
  | conflict {k z t d} (begin : spent b.plan n k t) (width : ℕ → ℤ)
      (base : width 0 ≤ hi-lo) (grow : ∀ j < k, width (j+1) ≤ 2 * width j)
      (formed : big b.plan n ≤ 3*width k) : Trace k z t d
  | copy {k y r h z t d} (past : Trace k y r h)
      (seen : see (shown u) (n+1) w y r = some h)
      (step : r+lower b.plan.R (n+1) ≤ t)
      (near : |z-y| ≤ big b.plan n) (same : h.color = d.color) : Trace (k+1) z t d

variable {u w n x lo hi} {k : ℕ} {z : ℤ} {t : Time} {d : Paint}

/-- All costs in a backward trace are paid in physical time. -/
theorem Trace.elapsed (a : Trace u w n x lo hi k z t d) : spent b.plan n k t := by
  induction a with
  | localRoot h => simpa [spent] using h
  | boundary h => simpa [spent] using h
  | conflict h => exact h
  | copy _ _ step _ _ ih =>
    rw [spent,Nat.cast_succ,add_mul,one_mul,← add_assoc]
    exact (add_le_add_left ih _).trans step

def goodStart (y : ℤ) :=
  outsideGap (b := b) n x lo hi y → germBlue (shown u) w m.msg n (start b.plan n) y

/-- A source of a different color must either be within reach of
the outer boundary or have grown from the exceptional run. -/
theorem Trace.alternatives (a : Trace u w n x lo hi k z t d)
    (init : ∀ y, goodStart m (u := u) (w := w) (n := n) (x := x) (lo := lo) (hi := hi) y) :
    d.color = m.msg ∨
    (∃ y, (y < left b.plan n x ∨ right b.plan n x ≤ y) ∧
      |z-y| ≤ ((k:ℤ)+2)*big b.plan n) ∨
    ∃ j ≤ k, ∃ width : ℕ → ℤ, width 0 ≤ hi-lo ∧
      (∀ i < j, width (i+1) ≤ 2 * width i) ∧ big b.plan n ≤ 3*width j := by
  induction a with
  | localRoot _ q a v i =>
    have l : recent b.plan n (start b.plan n) (start b.plan n) :=
      ⟨le_rfl,lt_add_of_pos_right _ (by
        have := (scales_pos b.plan.large n).2.2
        positivity)⟩
    exact Or.inl (i.symm.trans ((init _ q).1.2.2 _ _ _ a l v))
  | boundary _ e a =>
    exact Or.inr (Or.inl ⟨_,e,by simpa using a⟩)
  | conflict _ width h g r => exact Or.inr (Or.inr ⟨_,le_rfl,width,h,g,r⟩)
  | @copy k y r h z t d _ _ _ near same ih =>
    rcases ih with e|⟨y',q,f⟩|⟨j,g,h⟩
    · exact Or.inl (same.symm.trans e)
    · refine Or.inr (Or.inl ⟨y',q,(abs_sub_le z y y').trans ?_⟩)
      rw [Nat.cast_succ]
      linarith
    · exact Or.inr (Or.inr ⟨j,Nat.le_succ_of_le g,h⟩)

variable (u w n x)

/-- The remaining deterministic origin claim for D. The gap and
its witnesses are common to all matching letters. A colony flag
requires an ancestry long enough for at least Q* dwells. -/
def Attributed :=
  ∃ l h, h-l ≤ 7*span b.plan n ∧
    (∀ y, goodStart m (u := u) (w := w) (n := n) (x := x) (lo := l) (hi := h) y) ∧
    ∀ y, inK b.plan n x y → ∀ z t d, across b.plan (n+1) y z →
      recent b.plan (n+1) (start b.plan (n+1)) t →
      see (shown u) (n+1) w z t = some d →
      ∃ k, Trace u w n x l h k z t d ∧ (d.colony = true → Q b.plan.R (n+1) ≤ k)

/-- Geometry, the elapsed clock and the measured spread of the
one gap force the displayed letter's color and germ-level flag. -/
theorem inherits (hf : Ready b.plan) (wide : wideEnough ≤ b.plan.R)
    (a : Attributed m u w n x) {y : ℤ} (i : inK b.plan n x y)
    (inside : across b.plan (n+1) y z) (r : recent b.plan (n+1) (start b.plan (n+1)) t)
    (s : see (shown u) (n+1) w z t = some d) :
    d.color = m.msg ∧ d.colony = false := by
  obtain ⟨l,h,q,init,v⟩ := a
  obtain ⟨j,e,cost⟩ := v _ i _ _ _ inside r s
  have low := spent_le b.plan n e.elapsed r.1
  refine ⟨?_,Bool.eq_false_iff.mpr fun p => (young b.plan n hf).not_ge ((cost p).trans low)⟩
  rcases Trace.alternatives m e init with d|⟨v,p,bound⟩|⟨d,g,width,l,o,full⟩
  · exact d
  · have zK : x - big b.plan n < z ∧ z < x+2*big b.plan n := by
      change |z-y| < big b.plan n at inside
      rw [abs_lt] at inside
      unfold inK at i
      omega
    exact False.elim ((distant b.plan n low zK p).not_ge bound)
  · exact False.elim ((still_thin b.plan n wide width (l.trans q) (g.trans low) o).not_ge full)

end
end Gacs.Paper.Lift21
