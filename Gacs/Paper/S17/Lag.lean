module

public import Gacs.Paper.S17.Anchors

/-! Lemma 17.2(4) for §20. In the medium, observations precede
the actual switch. Do not substitute the switch-time neighbourhood
for that read. Thinning by one failed comparison in every two
visits suffices on the frozen interval. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {v w : Beam s} {t u i k : ℕ}

/-- Even without the slope invariant, every actual correction
with the designated sign is monotone in the signed coordinate. -/
theorem monotone_write {x : Ten.Input (Marked s)} {d : Bool → Depth}
    (p : x.center = v.cell t i) (q : (v.cell (t+1) i).age = correct x d)
    (r : (v.cell (t+1) i).addr = (v.cell t i).addr)
    (l : (v.cell t i).raise = v.rise) :
    line v t i ≤ line v (t+1) i := by
  have g := written (k := v.rise) (y := (v.cell (t+1) i).toCell) x d
    (by rw [p]; exact r) q (by rw [p]; exact l) (timeAt v t i)
  rw [p] at g
  change line v (t+1) i = if moves x d then line v t i + 2 else line v t i at g
  rw [g]
  split <;> omega

structure Seen (v w : Beam s) (t i u : ℕ) : Prop where
  atMost : u ≤ t
  stable : ∀ n, u ≤ n → n ≤ t → v.cell n i = v.cell u i
  same : timeAt v t i = timeAt v u i
  ownDepth : v.depth t i = v.depth u i
  old : (v.cell (t+1) i).age = correct (triple v w u i) (v.depth t i)
  depth : 1 < (v.depth t i (!v.toward)).val

def current (v w : Beam s) (t i : ℕ) :=
  (v.cell (t+1) i).age = correct (triple v w t i) (v.depth t i)

def actual (v w : Beam s) (t i : ℕ) := ∃ u, Seen v w t i u

/-- The value of the integrated height at the acting site is
unchanged between its own read and its own next switch. -/
theorem rigid (a : Seen v w t i u) : line v t i = line v u i := by
  rw [line,line,a.same,a.stable _ a.atMost le_rfl]

/-- An old strict minimum cannot cease to be a minimum while
the site is held and its neighbours only move upward. -/
theorem persists (p : i < v.d) (m : ∀ j, j ≤ v.d → line v u j ≤ line v t j)
    (e : line v t i = line v u i) (g : fits (line v u) i) : fits (line v t) i := by
  have a := m (i+1) p
  have b := m (i-1) (by omega)
  unfold fits at *
  omega

def eligible (v w : Beam s) (t : ℕ) :=
  contact v w t ∧ marked v t ∧ fracture v w t ∧ slope (line v t) v.d

/-- A delayed read can disagree with the current write only by
holding a now-enabled site. It can never order a wrong new step. -/
theorem delayed (p : i < v.d) (a : Seen v w t i u)
    (f : eligible v w u) (g : eligible v w t)
    (m : ∀ j, j ≤ v.d → line v u j ≤ line v t j)
    (e : ¬current v w t i) :
    (v.cell (t+1) i).age = (v.cell t i).age ∧
      fits (line v t) i ∧ ¬fits (line v u) i := by
  have x := orders f.1 f.2.1 f.2.2.1 f.2.2.2 p (show 1 < (v.depth u i (!v.toward)).val by rw [← a.ownDepth]; exact a.depth)
  rw [← a.ownDepth] at x
  have y := orders g.1 g.2.1 g.2.2.1 g.2.2.2 p a.depth
  have r := a.stable t a.atMost le_rfl
  have j : (triple v w t i).center = (triple v w u i).center := r
  unfold current correct at e
  rw [a.old,correct,x,y,j] at e
  by_cases h : fits (line v u) i
  · exact False.elim (e (by rw [ite_eq_left h,ite_eq_left (persists p m (rigid a) h)]))
  have d : fits (line v t) i := by
    by_contra l
    exact e (by rw [ite_eq_right h,ite_eq_right l])
  refine ⟨?_,d,h⟩
  rw [a.old,correct,x,ite_eq_right h,r]
  rfl

end
end Gacs.Paper.Seventeen
