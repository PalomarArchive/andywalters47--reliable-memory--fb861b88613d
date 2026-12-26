module

public import Gacs.Paper.S07.SwitchEvents

/-! Definition 7.19 as a family of local conditions over the
actual discrete probability space, with rational left endpoints. -/

@[expose] public section

namespace Gacs.Paper.Seven

open MeasureTheory ProbabilityTheory
open Gacs.Strong (Word Triple Table Path Past Runs line localRow rowLaw Row mapLaw)
open scoped ENNReal Classical
noncomputable section


variable {q : ℕ} {l : Time} {ε : ℝ} {i : Primitive} {V : Rectangle}

/-- Every permitted window for Definition 7.19 has room for
the first grid update strictly after the left endpoint. -/
theorem initial_inside (ok : authorized i V) : inside V ⌊V.low⌋₊ := by
  have e : 1 ≤ duration i := by cases i <;> norm_num [duration]
  refine ⟨⟨le_rfl,by rw [ok.1]; omega⟩,Nat.lt_floor_add_one _,?_⟩
  rw [ok.2.1]
  exact add_le_add (Nat.floor_le zero_le) e

/-- A computation or coin window includes both attempted
updates. At the zero left endpoint the relevant one is at 1. -/
theorem final_inside (ok : authorized i V) (long : duration i = 2) :
    inside V (attempt V.low) := by
  by_cases z : V.low = 0
  · simpa only [attempt,z,ite_true,Nat.floor_zero] using initial_inside ok
  simp only [attempt,ite_eq_right z,inside,Nat.cast_succ]
  refine ⟨(initial_inside ok).1,(Nat.lt_floor_add_one _).trans (lt_add_one _),?_⟩
  rw [ok.2.1,long,add_assoc,one_add_one_eq_two]
  exact add_le_add_left (Nat.floor_le zero_le) _

/-- The published charges lie in the unit interval in the
small-noise regime. -/
theorem charge_le (small : ε ≤ 1/2) (i : Primitive) : charge ε i ≤ 1 := by
  cases i <;> simp only [charge,ENNReal.ofReal_le_one] <;> linarith

variable (Tr : MarkedRule q)

/-- All four event functions are measurable, including those
referring to delayed switching dates. -/
theorem primitive_meas (s : l ≤ 1) (x : ℤ) (a : Time) (i : Primitive) :
    MeasurableSet {w | primitiveEvent Tr l (hold w) x a i} := by
  cases i with
  | short =>
    have none : {w : Paths (q+1) | tooShort l (hold w) x a} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ => no_short s
    exact none.symm ▸ MeasurableSet.empty
  | long =>
    simp only [primitiveEvent,long_iff]
    exact measurableSet_eq_fun (Strong.read_point _ _) (Strong.read_point _ _)
  | comput => exact (computation_meas x Tr l a).compl
  | coin j => exact coin_meas x a j

def primVar (l : Time) (ε : ℝ) (s : l ≤ 1) (small : ε ≤ 1/2) :
    Tests (Paths (q+1)) Primitive where
  bound := charge ε
  unit := charge_le small
  event i V := if authorized i V then
    {w | primitiveEvent Tr l (hold w) V.left V.low i} else ∅
  meas i V := by split; exact primitive_meas Tr s _ _ _; exact MeasurableSet.empty
  empty i V h := by
    split
    · rename_i ok
      have a := initial_inside ok
      unfold inside at a
      rw [h] at a
      contradiction
    · rfl

/-- A rational time and integer site have precisely the
advertised event in the corresponding window. -/
theorem primitive_window (s : l ≤ 1) (small : ε ≤ 1/2)
    (x : ℤ) (a : Time) (rat : ∃ r : ℚ, (a:ℝ) = r) (i : Primitive) :
    (primVar Tr l ε s small).event i ⟨x,x+1,a,a+duration i⟩ =
    {w | primitiveEvent Tr l (hold w) x a i} := by
  have ok : authorized i ⟨x,x+1,a,a+duration i⟩ := ⟨rfl,rfl,rat⟩
  simp only [primVar,ite_eq_left ok]

end
end Gacs.Paper.Seven
