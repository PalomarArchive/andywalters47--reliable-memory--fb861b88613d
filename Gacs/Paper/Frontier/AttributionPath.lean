module

public import Gacs.Paper.Frontier.AttributionWindow

/-! §20.6. Reduce color attribution to the endpoints of actual
time-decreasing paths. Receipt of a valid upper letter with the
same color ends the proof immediately at the original pitch. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.Attribution
open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} (j : Stage p d)

/-- A backward path from a queried lower point with no directly
matching upper color. Each extension spends a whole read slice.
The record retains the physical positions of both hops of a birth. -/
inductive Path (x : ℤ) (a : ℕ) : ℤ → Time → Prop
  | demand {y v} (near : SelfOrg.across p.base.plan j.n x y)
      (date : SelfOrg.recent p.base.plan j.n (due p.base.plan j.n a) v)
      (here : j.present y v)
      (different : ¬Twenty.Attribution.matchUp p.qread j.w j.n x a (j.pigment y v)) :
      Path x a y v
  | back {y v z u r} (next : Path x a y v)
      (keep : inside j x y) (available : budget j a r)
      (spend : r+slice j = v) (previous : SelfOrg.recent p.base.plan j.n r u)
      (physical : Segment j z u y v) : Path x a z u

/-- Each exit is a specific point on the path. Arbitrary old,
unrelated, or merely adjacent wrong-colored cells do not qualify. -/
inductive Exit (x : ℤ) (a : ℕ) (y : ℤ) (v : Time) : Prop
  | wall (edge : ¬inside j x y)
  | base (early : ¬∃ r, budget j a r ∧ r+slice j = v)
  | new {r} (keep : inside j x y) (paid : budget j a r) (cost : r+slice j = v)
      (fresh : isolated j y r v)

variable {j} {x y z : ℤ} {a : ℕ} {v u : Time}

theorem Segment.facts (h : Segment j z u y v) :
    j.present z u ∧ u < v ∧ j.pigment z u = j.pigment y v ∧ |z-y| ≤ 2*(j.M.B:ℤ) := by
  cases h with
  | one h => exact ⟨h.old,h.earlier,h.hue,h.distance.trans (by omega)⟩
  | @arm l r h k =>
    have a := h.distance
    have b := k.distance
    have c := abs_sub_le z l y
    exact ⟨h.old,h.earlier.trans k.earlier,h.hue.trans k.hue,by omega⟩

theorem Path.facts (h : Path j x a y v) :
    j.present y v ∧ v ≤ due p.base.plan j.n a ∧
    ¬Twenty.Attribution.matchUp p.qread j.w j.n x a (j.pigment y v) := by
  induction h with
  | demand _ date here diff => exact ⟨here,date.1,diff⟩
  | back _ _ _ _ _ hop ih =>
    obtain ⟨on,before,hue,_⟩ := hop.facts
    rw [hue]
    exact ⟨on,before.le.trans ih.2.1,ih.2.2⟩

/-- Integer rank even for staggered real-valued observation times. -/
theorem decreases (j : Stage p d) {r : Time} (pay : r+slice j = v) (h : u ≤ r) :
    ⌊6*(u:ℝ)⌋₊ < ⌊6*(v:ℝ)⌋₊ := by
  have paid := price j
  rw [← NNReal.coe_le_coe] at h paid
  rw [←pay]
  apply Nat.le_floor
  have b := Nat.floor_le (show (0:ℝ) ≤ 6*(u:ℝ) by positivity)
  push_cast at *
  linarith

/-- A failure of color ancestry is witnessed at a boundary, a time
cut, or a genuinely isolated birth. The minimum is on the same path
class as the original read. -/
theorem obstruction (clean : downward j.w j.n x a)
    (h : Path j x a y v) (bad : ¬root j x a y v) :
    ∃ z t, Path j x a z t ∧ Exit j x a z t ∧ ¬root j x a z t := by
  let P (i : ℕ) := ∃ z t, Path j x a z t ∧ ¬root j x a z t ∧ ⌊6*(t:ℝ)⌋₊ = i
  have existsBad : ∃ i, P i := ⟨_,y,v,h,bad,rfl⟩
  obtain ⟨z,t,path,no,k⟩ := Nat.find_spec existsBad
  refine ⟨z,t,path,?_,no⟩
  by_cases keep : inside j x z
  · by_cases ready : ∃ r, budget j a r ∧ r+slice j = t
    · obtain ⟨r,pay,cost⟩ := ready
      obtain ⟨occ,date,_⟩ := path.facts
      rcases earlier clean keep pay date cost occ with ⟨l,s,old,hop⟩|fresh
      · exact False.elim <| Nat.find_min existsBad ((decreases j cost old.1).trans_eq k)
          ⟨l,s,.back path keep pay cost old hop,fun root₀ => no (hop.inherit occ root₀),rfl⟩
      exact .new keep pay cost fresh
    exact .base ready
  exact .wall keep

end
end Gacs.Paper.Frontier.Stage.Attribution
