module

public import Gacs.Paper.S14.Expiration

/-! What “shorter end” on pp.135–136, 211–212
requires for the actual five-colony interval.
Correction recorded on #4109. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} (e : Ends s)

def coversCenter := (e false).val ≤ center s ∧ center s ≤ (e true).val

def spanTo (j : Bool) := |(e j).val-center s|

def population := measureSize e + 1

def finished (j : Bool) := (e j).val = germEnd s j

def shorter :=
  decide (finished e false ∨
    (¬finished e true ∧ spanTo e true ≤ spanTo e false))

/-- The inclusive cardinality of a germ centered
somewhere on its interval equals one plus its two
reaches and fits the G-size field. Equality to 5Q
holds exactly at two saturated ends. -/
theorem count_germ (a : coversCenter e) :
    population e = 1 + spanTo e false + spanTo e true ∧
    (∃ n : GSize s, 0 < n.val ∧ (n.val:ℤ) = population e) ∧
    (population e = 5*s.Q ↔ finished e false ∧ finished e true) := by
  have l := (e false).property
  have r := (e true).property
  rw [Set.mem_Ico] at l r
  unfold coversCenter at a
  simp only [spanTo,abs_of_nonneg (sub_nonneg.mpr a.2),
    abs_of_nonpos (sub_nonpos.mpr a.1),population,measureSize,
    finished,germEnd,Bool.false_eq_true,ite_false,ite_true]
  refine ⟨by omega,⟨⟨((e true).val-(e false).val+1).toNat,by omega⟩,by dsimp; omega,
    by dsimp; omega⟩,by omega⟩

/-- With both directions open choose the shorter,
keeping the printed right tie. At either limit
the unsaturated side is chosen instead, as on p.212. -/
theorem open_direction :
    (¬finished e false → ¬finished e true →
      (shorter e = true ↔ spanTo e true ≤ spanTo e false)) ∧
    (¬(finished e false ∧ finished e true) → ¬finished e (shorter e)) := by
  constructor
  · intro a b
    simp [shorter,a,b]
  · intro k
    by_cases a : finished e false
    · simp [shorter,a]
      exact fun b => k ⟨a,b⟩
    by_cases b : finished e true
    · simp [shorter,a,b]
    cases shorter e <;> assumption

/-- If only the right arm grows from a singleton
then each subsequent nonsingleton has left as its
shorter end. A direction computed once for the
entire work period cannot stay correct through
even the first expansion. -/
theorem first_turn (x : Address s) (m : x.val = center s)
    (l : e false = x) (p : x.val < (e true).val) :
    shorter (fun _ => x) = true ∧ shorter e = false := by
  have q := (stages s).1
  have a : ¬finished (fun _ => x) true := by
    simp [finished,germEnd,m,center]
    omega
  have b : ¬finished e false := by
    simp [finished,germEnd,l,m,center]
    omega
  simp [shorter,a,b,spanTo,l,m]
  omega

end
end Gacs.Paper.Fourteen
