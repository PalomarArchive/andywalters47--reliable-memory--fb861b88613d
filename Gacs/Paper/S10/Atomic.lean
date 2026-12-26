module

public import Gacs.Paper.S10.GridDates

/-! Condition 10.16(c,e) for Example 10.17. Direct
protection gives a legal local successor even when the
apparent neighbors are ruined. Neighbor protection gives
the actual adjacent letters at one common observation date. -/

@[expose] public section

namespace Gacs.Paper.Ten

open MeasureTheory
open scoped Classical ENNReal
noncomputable section

open Seven (Paths MarkedRule Det Rand attach timeMark fair)
open Gacs.Strong (Word Triple Table line localRow)
variable {q : ℕ}


open Seven (attempt)
variable {Tr : MarkedRule q} {w : Paths (q+1)} {n : ℕ} {x y : ℤ} {a u v : Time}
  {j : Bool}

/-- The central site agrees with its underlying original
row and the added bit is zero when protected. -/
theorem clear_row (f : clear (base q) 1 1 (mark Tr w) x a j) (p : y ∈ I 1 x j)
    (t : active 1 a n) : rows Tr w n y = (w n y,false) := by
  have g : (rows Tr w n y).2 ≠ true := by
    have b := f.good p t
    rw [mark,hold,Nat.floor_natCast] at b
    exact b
  exact Prod.ext (keep ..) (Bool.eq_false_iff.mpr g)

/-- A correct update at the last attempted date has exactly
the intended robust Det, including a zero Bad bit. -/
theorem goal_row (f : clear (base q) 1 1 (mark Tr w) x a j) (t : active 1 a ((n:Time)+1)) :
    (base q).det (mark Tr w x (n+1)) = (Tr (localRow line w n x),false) := by
  have p := center_in (by decide : 0 < 1) x j
  have h : active 1 a ((n+1:ℕ):Time) := by rwa [Nat.cast_succ]
  rw [← Nat.cast_succ,mark,hold,Nat.floor_natCast,clear_row f p h,← correct f p t]
  rfl

def intended (w : Paths (q+1)) (n : ℕ) (x : ℤ) : Input (Base q) :=
  ⟨(w n x,false),fun j => (w n (shift x j 1),false),fun _ => true⟩

/-- Restoring only the original neighboring letters supplies
a witness to legality, with no need to assert these are their
actual robust states. -/
theorem base_legal (f : clear (base q) 1 1 (mark Tr w) x a false) :
    validStep (base q) (baseTr Tr) (mark Tr w) x ((attempt a:Time)+1) := by
  let n := attempt a
  refine ⟨_,predecessor (rows Tr w) _ n,intended w n x,?_,?_,?_⟩
  · exact (clear_row f (center_in (by decide) x _) (attempt_range a).1).symm
  · exact ⟨Bool.false_ne_true,fun _ => Bool.false_ne_true⟩
  · exact goal_row f (attempt_range a).2.1

/-- In W₁ every unit neighbor is a visible occupied cell.
The actual full input equals the witness at that date. -/
theorem actual_input (f : clear (base q) 1 1 (mark Tr w) x a true)
    (t : active 1 a n) :
    neighborhood (base q) 1 (atTime (mark Tr w) n) x = intended w n x := by
  let ξ := atTime (mark Tr w) n
  have vals (y) (p : y ∈ I 1 x true) : ξ y = (w n y,false) := by
    simpa only [ξ,atTime,mark,hold,Nat.floor_natCast] using clear_row f p t
  have center := vals _ (center_in (by decide) x _)
  have edge (j : Bool) : shift x j 1 ∈ I 1 x true := by
    rw [in_I]
    cases j <;> simp [shift] <;> omega
  have ports (j : Bool) : port (base q) 1 ξ x j = ((w n (shift x j 1),false),true) := by
    have a : (base q).present (ξ x) := by rw [center]; exact Bool.false_ne_true
    have b : (base q).present (ξ (shift x j 1)) := by
      rw [vals _ (edge j)]
      exact Bool.false_ne_true
    rw [unit_port _ a b trivial,vals _ (edge j)]
  change neighborhood (base q) 1 ξ x = _
  simp only [neighborhood,center,ports,intended]

/-- The midpoint of the common predecessor row is a valid
atomic observation of the three real robust states. -/
theorem base_atomic (f : clear (base q) 1 1 (mark Tr w) x a true) :
    atomic (base q) (baseTr Tr) 1 one (mark Tr w) x (attempt a) ((attempt a:Time)+1) := by
  let n := attempt a
  refine ⟨n+1/2,lt_add_of_pos_right _ (by norm_num),?_,?_⟩
  · rw [add_assoc]
    exact add_le_add_right (by apply NNReal.coe_le_coe.mp; norm_num [one]) _
  · have eq : atTime (mark Tr w) (n+1/2) = atTime (mark Tr w) n := by
      funext y
      have e : ⌊(n:Time)+1/2⌋₊ = n := (Nat.floor_eq_iff zero_le).mpr
        ⟨le_self_add,add_lt_add_right (by norm_num) _⟩
      rw [atTime,atTime,mark,hold,hold,e,Nat.floor_natCast]
    rw [eq,actual_input f (attempt_range a).1]
    exact ⟨⟨Bool.false_ne_true,fun _ => Bool.false_ne_true⟩,goal_row f (attempt_range a).2.1⟩

end
end Gacs.Paper.Ten
