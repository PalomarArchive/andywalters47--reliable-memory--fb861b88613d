module

public import Gacs.Paper.Amplifier.Clean

/-! Consumer E, §21.3 to §21.4. Locate
the last loss of contact by supremum, so
the attacker assumptions are only needed
on a genuine trailing gap. Time and all
body-overlap inequalities stay half-open. -/

@[expose] public section

namespace Gacs.Paper.SelfOrg

open MeasureTheory Eleven
open scoped Classical ENNReal
noncomputable section

variable {b : Bottom} (u : Image b) (w : Sample b) (n : ℕ) (x : ℤ)

def touches (r : Time) := ∃ y d, across b.plan n x y ∧ see u n w y r = some d

def backed (r : Time) :=
  ∃ y d, |y-x| < 3*(B b.plan.R n:ℤ) ∧ see u n w y r = some d

def control (r : Time) :=
  backed u w n x r ∧ ∃ t, recent b.plan n r t ∧ touches u w n x t

def look (f : Layout) (n : ℕ) : Time := (Twelve.span₀+2:Time)*upper f.R n

def trailing (d t : Time) :=
  d ≤ t ∧ (∀ r < d, ∃ s, r < s ∧ s < d ∧ touches u w n x s) ∧
  ∀ r, d ≤ r → r ≤ t → ¬touches u w n x r

/-- A tile with a specified color is
controlled independently of that color. -/
theorem controlled {r : Time} {s : Strong.Word 1} (p : blue u w s n r x) :
    control u w n x r := by
  obtain ⟨y,t,g,d,e,z⟩ := p.2.1
  exact ⟨p.1,t,e,y,g,d,z⟩

/-- Actual overlap supplies current
control and saves every earlier contact
test because the window contains now. -/
theorem occupied_controls {r : Time} (g : touches u w n x r) :
    control u w n x r := by
  obtain ⟨y,d,k,l⟩ := g
  have := (scales_pos b.plan.large n).2.2
  refine ⟨⟨y,d,?_,l⟩,r,⟨le_rfl,?_⟩,y,d,k,l⟩
  · unfold across at k
    omega
  exact lt_add_of_pos_right _ (by positivity)

/-- On an orbit with a regular history,
contact lasts on some right interval,
even when the instant is a switch. -/
theorem touch_after (o : Orbit b) (h : markedHistory o n w) {r : Time}
    (s : touches (shown o) w n x r) :
    ∃ v > r, ∀ a, r ≤ a → a < v → touches (shown o) w n x a := by
  obtain ⟨y,d,g,z⟩ := s
  obtain ⟨v,p,e⟩ := h.1.right y r
  refine ⟨v,p,fun a l k => ⟨y,d,g,?_⟩⟩
  rw [see_hist,e a l k,← see_hist]
  exact z

/-- From an earlier contact and absence
now follows an exact trailing gap, whose
left endpoint is not a time of contact. -/
theorem last_gap (o : Orbit b) (h : markedHistory o n w) {r t : Time}
    (e : r ≤ t) (p : touches (shown o) w n x r) (k : ¬touches (shown o) w n x t) :
    ∃ d, r < d ∧ trailing (shown o) w n x d t := by
  let D := {a | a ≤ t ∧ touches (shown o) w n x a}
  have m : r ∈ D := ⟨e,p⟩
  have g : BddAbove D := ⟨t,fun _ i => i.1⟩
  have j : sSup D ≤ t := csSup_le ⟨_,m⟩ fun _ i => i.1
  have lt {a : Time} (l : a ∈ D) : a < sSup D := by
    obtain ⟨v,b₀,b₁⟩ := touch_after w n x o h l.2
    have at₀ : a < t := lt_of_le_of_ne l.1 fun q => k (q ▸ l.2)
    obtain ⟨z,low,high⟩ := exists_between (lt_min b₀ at₀)
    have y := lt_min_iff.mp high
    exact low.trans_le (le_csSup g (show z ∈ D from ⟨y.2.le,b₁ z low.le y.1⟩))
  refine ⟨_,lt m,j,?_,?_⟩
  · intro a l
    obtain ⟨z,b₀,b₁⟩ := exists_lt_of_lt_csSup ⟨_,m⟩ l
    exact ⟨z,b₁,lt b₀,b₀.2⟩
  intro z b₀ b₁ b₂
  exact b₀.not_gt (lt (show z ∈ D from ⟨b₁,b₂⟩))

end
end Gacs.Paper.SelfOrg
