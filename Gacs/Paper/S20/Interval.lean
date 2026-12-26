module

public import Gacs.Paper.S20.Growth

/-! Consumer F, 20.7. Pay the duration of
the March counters in (19.7), keep the
two unsafe end pieces, and use the middle
third of the test interval. The alternatives
only ask for one neighboring dwell around
an actual contact or safe silence within
an interval of absence. -/

@[expose] public section

namespace Gacs.Paper.Twenty

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen
open scoped Classical ENNReal
noncomputable section

def safeAge (s : Level) (a : Option (Age s)) :=
  a = none ∨ ∃ b, a = some b ∧ s.plan.K*s.Q < b.val ∧ b.val+s.plan.K*s.Q ≤ s.process

def unitT (s : Level) : ℝ :=
  p₁ * s.plan.R * s.next.P * s.Q * (s.low:ℝ)

def reserve (s : Level) := 3*unitT s

def cut (a b q : ℝ) (f : ℝ → Prop) := ∀ y : ℝ, a+q ≤ y → y+q ≤ b → f y

structure Dwell (s : Level) (f g : ℝ → Prop) (l u : ℝ) : Prop where
  body : ∀ t, l ≤ t → t ≤ u → g t →
    ∃ a b : ℝ, a ≤ t ∧ t ≤ b ∧ a+108*unitT s ≤ b ∧ cut a b (reserve s) f
  empty : ∀ a b, l ≤ a → b ≤ u → (∀ t, a ≤ t → t ≤ b → ¬g t) →
    cut a b (reserve s) f

variable {s : Level} {l u : ℝ} {f g : ℝ → Prop}

/-- The time unit includes all p₁ calls
of a March phase and is positive. -/
theorem unit_pos (s : Level) : 0 < unitT s := by
  have a : (0:ℝ) < s.low := NNReal.coe_pos.mpr (limits s).2.2.1
  have k := (Eleven.lengths s.plan (s.n+1)).2.2.1
  change 0 < s.next.P at k
  have y := (stages s).1
  have z := s.plan.large
  unfold unitT
  have : 0 < p₁ := by decide
  positivity

/-- On a short enough interval there
is one safe piece at least as long as
a third of the interval minus both ends.
The containing dwell need not extend
equally far in both directions. -/
theorem interval (h : Dwell s f g l u) {x d : ℝ} (i : l ≤ x) (j : x+3*d ≤ u)
    (p : 2*reserve s ≤ d) (q : d ≤ 36*unitT s) :
    ∃ y, x ≤ y ∧ y+d ≤ x+3*d ∧ cut y (y+d) (reserve s) f := by
  have z := unit_pos s
  have e : 0 ≤ d := by unfold reserve at p; linarith
  by_cases c : ∃ t, x+d ≤ t ∧ t ≤ x+2*d ∧ g t
  · obtain ⟨t,b,m,k⟩ := c
    obtain ⟨a,v,n,o,r,w⟩ := h.body t (by linarith) (by linarith) k
    by_cases y : t+d ≤ v
    · exact ⟨t,by linarith,by linarith,fun _ a' b' => w _ (by linarith) (by linarith)⟩
    exact ⟨t-d,by linarith,by linarith,fun _ a' b' => w _ (by linarith) (by linarith)⟩
  exact ⟨x+d,by linarith,by linarith,
    h.empty _ _ (by linarith) (by linarith) (fun t a' b' c' => c ⟨t,a',by linarith,c'⟩)⟩

/-- Two applications, first on the left,
then on the right, leave four whole
charged units of simultaneous safe time.
The only geometric inputs are the individual
neighbor dwell and silence tests. -/
theorem simultaneous {e w : ℝ → Prop} (h : Dwell s f g l u) (k : Dwell s e w l u)
    (r : l+108*unitT s ≤ u) :
    ∃ t : ℝ, l ≤ t ∧ t+4*unitT s ≤ u ∧
      ∀ y, t ≤ y → y ≤ t+4*unitT s → f y ∧ e y := by
  have z := unit_pos s
  obtain ⟨x,b,c,m⟩ := interval h (x := l) (d := 36*unitT s) le_rfl (by linarith)
    (by unfold reserve; linarith) le_rfl
  obtain ⟨y,b',c',m'⟩ := interval k (x := x+reserve s) (d := 10*unitT s)
    (by unfold reserve; linarith) (by unfold reserve; linarith)
    (by unfold reserve; linarith) (by linarith)
  unfold cut reserve at m m'
  unfold reserve at b' c'
  refine ⟨y+3*unitT s,by linarith,by linarith,?_⟩
  intro v v₀ v₁
  exact ⟨m _ (by linarith) (by linarith),m' _ (by linarith) (by linarith)⟩

end
end Gacs.Paper.Twenty
