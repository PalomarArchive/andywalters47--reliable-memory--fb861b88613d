module

public import Band24

/-! commonLatch on the joint tree, 24 Dec. **The damage interface for a clear task.**

`Clean e v₀ v₁`: away from two dates nothing is damaged in the padded window. It holds for every
task under the wide guard (`clean_of`). From it, with both dates kept off by twenty dwells:
`Clean.band` (twin of `Thrust.calm_of`: the band of a visible neighbour is undamaged),
`Clean.tested` (twin of `Shelter.tested`: every cell around the task is tested),
`Clean.rim` (twin of `Shelter.neighbour_rim`). -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Clear24
set_option linter.concreteInstances false
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Stage
open WorkBand.Cycle WorkBand.Cycle.Shelter
set_option maxRecDepth 4300
set_option maxHeartbeats 2500000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task} {k : Bool}
  {o x : ℤ} {d t T v₀ v₁ : Time}

def Clean (e : j.Task) (v₀ v₁ : Time) : Prop :=
  ∀ x ∈ Ten.I j.s.next.B e.x true, ∀ t, e.u < t+6*j.s.high → t ≤ e.v+3*j.s.high →
    (t+15*j.s.high ≤ v₀ ∨ v₀+15*j.s.high ≤ t) → (t+15*j.s.high ≤ v₁ ∨ v₁+15*j.s.high ≤ t) →
    j.h x t ∉ j.L.L.bad

/-- The stretch `[d,T]` keeps twenty dwells off both dates. -/
def Off (j : Stage (Assembly.receiver.design g) g.val) (v₀ v₁ d T : Time) : Prop :=
  (T+20*j.s.high ≤ v₀ ∨ v₀+20*j.s.high ≤ d) ∧ (T+20*j.s.high ≤ v₁ ∨ v₁+20*j.s.high ≤ d)

theorem clean_of (wide : Twenty.guarded j.r j.h e.x e.a true) : ∃ v₀ v₁, Clean e v₀ v₁ :=
  two_dates wide

theorem Off.at {a b : Time} (off : Off j v₀ v₁ d T) (lo : d < a+3*j.s.high) (hi : a ≤ T+3*j.s.high)
    (_ : a ≤ b) (_ : b ≤ a) :
    (a+15*j.s.high ≤ v₀ ∨ v₀+15*j.s.high ≤ a) ∧ (a+15*j.s.high ≤ v₁ ∨ v₁+15*j.s.high ≤ a) := by
  have pos : (0:ℝ) ≤ j.s.high := NNReal.coe_nonneg _
  constructor
  · rcases off.1 with q|q
    · left; rify at q hi ⊢; linarith only [q,hi,pos]
    right; rify at q lo ⊢; linarith only [q,lo,pos]
  rcases off.2 with q|q
  · left; rify at q hi ⊢; linarith only [q,hi,pos]
  right; rify at q lo ⊢; linarith only [q,lo,pos]

/-- Twin of `Thrust.calm_of`. -/
theorem Clean.band (c : Clean e v₀ v₁) (side : Ten.nearSide j.s.next.B e.x k o) (start : e.u ≤ d)
    (stop : T ≤ e.v) (off : Off j v₀ v₁ d T) : j.clearBand o d T := by
  have pos : (0:ℝ) ≤ j.s.high := NNReal.coe_nonneg _
  intro z reach t lo hi
  obtain ⟨a,b⟩ := off.at lo hi le_rfl le_rfl
  refine c z ?_ t ?_ ?_ a b
  · unfold Stage.reach at reach
    rw [Ten.in_I]
    cases k <;> simp only [Ten.nearSide,Bool.false_eq_true,ite_false,ite_true] at side ⊢ <;> omega
  · have h := start.trans_lt lo
    rify at h ⊢; linarith only [h,pos]
  rify at hi stop ⊢; linarith only [hi,stop]

/-- Twin of `Shelter.tested`. -/
theorem Clean.tested (c : Clean e v₀ v₁) (on : around e x) (date : t ∈ Set.Icc e.u e.v)
    (off : Off j v₀ v₁ t t) : guard j.M j.h x t true := by
  have pos : (0:ℝ) ≤ j.s.high := NNReal.coe_nonneg _
  apply Fourteen.cover
  rintro w low high ⟨z,side,bad⟩
  change t < w+4*j.s.high at low
  change w ≤ t+3*j.s.high at high
  have d1 := date.1
  have d2 := date.2
  refine c z (on side) w ?_ ?_ ?_ ?_ bad
  · rify at low d1 ⊢; linarith only [low,d1,pos]
  · rify at high d2 ⊢; linarith only [high,d2]
  · rcases off.1 with q|q
    · left; rify at q high ⊢; linarith only [q,high,pos]
    right; rify at q low ⊢; linarith only [q,low,pos]
  rcases off.2 with q|q
  · left; rify at q high ⊢; linarith only [q,high,pos]
  right; rify at q low ⊢; linarith only [q,low,pos]

#print axioms clean_of
#print axioms Clean.band
#print axioms Clean.tested
end
end Gacs.Paper.Frontier.Cradle.Glass.Clear24
