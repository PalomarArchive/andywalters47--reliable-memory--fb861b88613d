module

public import Gacs.Paper.Gap15.Visits

/-! G → 15.16. Rule out crossing or separation of the two opposite D15.15 boundaries, including simultaneous events. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

/-- The live state of the particle at each integer mesh
position, and whether its immediate left link was strong
immediately before a given date. -/
structure BandData where
  live : ℤ → Time → Prop
  priorLeft : ℤ → Time → Prop

/-- Signed coordinates, increasing in the direction of
retreat. Positive orientation tracks the left edge of the
right component. Negative orientation tracks the other edge.
Both refer to the same physical sites and instants. -/
def coord (positive : Bool) (x : ℤ) := if positive then x else -x

structure EdgeTrace (D : BandData) (positive : Bool) (T : Time) (n : ℕ) extends Route n where
  t : ℕ → Time
  strict : ∀ i < n, t i < t (i+1)
  limit : ∀ i ≤ n, t i ≤ T
  active : ∀ i ≤ n, ∀ u, t i ≤ u → u ≤ T → (i < n → u < t (i+1)) →
    D.live (coord positive (x i)) u
  death : ∀ i < n, x i < x (i+1) → x (i+1) = x i+1 ∧
    ¬D.live (coord positive (x i)) (t (i+1)) ∧
    (D.priorLeft (coord positive (x i)) (t (i+1)) ↔ positive = false)

variable {D : BandData} {T : Time} {n m i j : ℕ}

namespace EdgeTrace
variable (a : EdgeTrace D true T n) (b : EdgeTrace D false T m)

/-- A single retreat cannot go from one shared living
position to separated positions. The stationary cell would
have to be live at its own death. -/
theorem oneRight (h : i < n) (v : j ≤ m)
    (old : b.t j ≤ a.t (i+1)) (next : j < m → a.t (i+1) < b.t (j+1))
    (gap : -b.x j < a.x (i+1)) : -b.x j < a.x i := by
  rcases a.jump i h with k|k
  · omega
  obtain ⟨step,dead,_⟩ := a.death i h k
  have l : D.live (-b.x j) (a.t (i+1)) := b.active j v _ old (a.limit _ h) next
  by_contra! e
  have t : -b.x j = a.x i := by omega
  rw [t] at l
  exact dead l

/-- The symmetric event where the left path alone moved. -/
theorem oneLeft (h : i ≤ n) (v : j < m)
    (old : a.t i ≤ b.t (j+1)) (next : i < n → b.t (j+1) < a.t (i+1))
    (gap : -b.x (j+1) < a.x i) : -b.x j < a.x i := by
  rcases b.jump j v with k|k
  · omega
  obtain ⟨step,dead,_⟩ := b.death j v k
  have l : D.live (a.x i) (b.t (j+1)) := a.active i h _ old (b.limit _ v) next
  by_contra! e
  have t : a.x i = -b.x j := by omega
  rw [t] at l
  exact dead l

/-- Simultaneous retreats cannot cross. Swapping two sites
would land on a dead one. Leaving one common site would make
its left link both strong and weak at the same left limit. -/
theorem simultaneous (h : i < n) (v : j < m)
    (eq : a.t (i+1) = b.t (j+1))
    (gap : -b.x (j+1) < a.x (i+1)) : -b.x j < a.x i := by
  rcases a.jump i h with x|x <;> rcases b.jump j v with y|y
  · omega
  · have := (b.death j v y).1; omega
  · have := (a.death i h x).1; omega
  obtain ⟨r,dead,weak⟩ := a.death i h x
  obtain ⟨s,_,strong⟩ := b.death j v y
  have k : D.priorLeft (-b.x j) (b.t (j+1)) := strong.mpr rfl
  by_contra! z
  rcases z.eq_or_lt with u|u
  · rw [←u,←eq] at k
    exact Bool.noConfusion (weak.mp k)
  have t : -b.x (j+1) = a.x i := by omega
  have l : D.live (-b.x (j+1)) (b.t (j+1)) :=
    b.active _ v _ le_rfl (b.limit _ v) (b.strict _)
  rw [t,←eq] at l
  exact dead l

end EdgeTrace

end
end Gacs.Paper.Gap15
