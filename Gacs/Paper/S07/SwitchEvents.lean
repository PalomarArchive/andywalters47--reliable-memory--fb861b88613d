module

public import Gacs.Paper.S07.Primitive

/-! Measurability of Definition 7.19 on held discrete histories.
The first two switches are allowed to occur arbitrarily late or
never. A real-time observation can be grouped by its integer row. -/

@[expose] public section

namespace Gacs.Paper.Seven

open MeasureTheory ProbabilityTheory
open Gacs.Strong (Word Triple Table Path Past Runs line localRow rowLaw Row mapLaw)
open scoped ENNReal Classical
noncomputable section


variable {q : ℕ} (x : ℤ)

/-- Every fixed integer switch test is measurable. -/
theorem switch_meas (n : ℕ) :
    MeasurableSet {w : Paths q | switch (hold w) x n} := by
  cases n with
  | zero =>
    have eq : {w : Paths q | switch (hold w) x (0:ℕ)} = Set.univ :=
      Set.eq_univ_of_forall fun _ => Or.inl Nat.cast_zero
    rw [eq]
    exact MeasurableSet.univ
  | succ n =>
    simp only [Nat.cast_succ,grid_switch]
    exact (measurableSet_eq_fun (Strong.read_point (n+1) x) (Strong.read_point n x)).compl

/-- To recognize the next switching date it suffices to rule out
earlier integer switches. -/
theorem next_meas (a : Time) (n : ℕ) :
    MeasurableSet {w : Paths q | nextSwitch (hold w) x a n} := by
  have e : {w : Paths q | nextSwitch (hold w) x a n} =
      {w | a < (n:Time)} ∩ {w | switch (hold w) x n} ∩
      {w | ∀ j : ℕ, a < (j:Time) → (j:Time) < n → ¬switch (hold w) x j} := by
    ext w
    constructor
    · rintro ⟨l,s,h⟩
      exact ⟨⟨l,s⟩,fun j t u c => u.not_ge (h j t c)⟩
    · rintro ⟨⟨l,s⟩,b⟩
      refine ⟨l,s,?_⟩
      intro t u v
      obtain ⟨j,rfl⟩ := switches_integer (held_discrete _) v
      exact le_of_not_gt fun p => b j u p v
  rw [e]
  refine MeasurableSet.inter (MeasurableSet.inter ?_ (switch_meas x n)) ?_
  · by_cases e : a < n <;> simp [e]
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ => (switch_meas x j).compl

/-- The event specifying the two dates of Definition 7.19 is
measurable, including the special zero first date. -/
theorem pair_meas (a : Time) (i j : ℕ) :
    MeasurableSet {w : Paths q | pairAt (hold w) x a i j} := by
  change MeasurableSet ({w : Paths q | firstSwitch (hold w) x a i} ∩
    {w | nextSwitch (hold w) x i j})
  refine MeasurableSet.inter ?_ (next_meas x i j)
  by_cases e : a = 0
  · by_cases t : (i:Time) = 0 <;> simp [firstSwitch,e,t]
  · simpa only [firstSwitch,ite_eq_right e] using (next_meas (q := q) x a i)

/-- A real-time pair with a prescribed property exists on a
held path exactly when an integer pair has that property. -/
theorem pair_iff (a : Time) (w : Paths q) (p : Time → Time → Prop) :
    (∃ u v, pairAt (hold w) x a u v ∧ p u v) ↔
      ∃ i j : ℕ, pairAt (hold w) x a i j ∧ p i j := by
  constructor
  · rintro ⟨u,v,t,b⟩
    obtain ⟨i,rfl⟩ := switches_integer (held_discrete _) (first_is_switch t.1)
    obtain ⟨j,rfl⟩ := switches_integer (held_discrete _) t.2.2.1
    exact ⟨i,j,t,b⟩
  · rintro ⟨i,j,t,b⟩
    exact ⟨i,j,t,b⟩

/-- The upper dwell failure is the absence of a switch at
the single integer in the window. -/
theorem long_iff (a : Time) (w : Paths (q+1)) :
    tooLong (hold w) x a ↔ w (⌊a⌋₊+1) x = w ⌊a⌋₊ x := by
  constructor
  · intro h
    by_contra ne
    exact h ⟨_,Nat.lt_floor_add_one _,add_le_add_left (Nat.floor_le zero_le) _,
      (grid_switch w x _).mpr ne⟩
  · rintro e ⟨v,t,l,s⟩
    obtain ⟨j,rfl⟩ := switches_integer (held_discrete _) s
    have hi : j ≤ ⌊a⌋₊+1 := by rwa [← Nat.floor_add_one zero_le,Nat.le_floor_iff zero_le]
    have lo : ⌊a⌋₊ < j := (Nat.floor_lt zero_le).mpr t
    rw [show j = ⌊a⌋₊+1 by omega,Nat.cast_succ,grid_switch] at s
    contradiction

variable (Tr : MarkedRule q) (l : Time)

/-- All possible observations of the predecessor triple in
the real interval constitute a countable union of events. -/
theorem observation_meas (u : Time) (j : ℕ) :
    MeasurableSet {w : Paths (q+1) | observedAt Tr l (hold w) x u j} := by
  let active := fun n : ℕ => ∃ t : Time, u < t ∧ t ≤ j-l/2 ∧ ⌊t⌋₊ = n
  have eq : {w : Paths (q+1) | observedAt Tr l (hold w) x u j} =
      {w | ∃ n : ℕ, active n ∧ Det (w j x) = Tr (localRow line w n x)} := by
    ext w
    simp only [Set.mem_ofPred_eq,observedAt,hold,Nat.floor_natCast,atTime,triple,localRow,line]
    constructor
    · rintro ⟨t,m,e,d⟩
      exact ⟨_,⟨t,m,e,rfl⟩,d⟩
    · rintro ⟨_,⟨t,m,e,rfl⟩,d⟩
      exact ⟨t,m,e,d⟩
  rw [eq]
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro n
  by_cases e : active n
  · simp only [e,true_and]
    exact measurableSet_eq_fun ((measurable_of_finite Det).comp (Strong.read_point j x))
      ((measurable_of_finite Tr).comp (Strong.read_local line n x))
  · simp [e]

/-- The computation test includes no uncountable union of
switching or observation events. -/
theorem computation_meas (a : Time) :
    MeasurableSet {w : Paths (q+1) | computed Tr l (hold w) x a} := by
  simp only [computed,pair_iff x a,Set.ofPred_exists]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
    (pair_meas x a i j).inter (observation_meas x Tr l i j)

/-- The requested value at the actual second switching time
is a measurable event. -/
theorem coin_meas (a : Time) (b : Bool) :
    MeasurableSet {w : Paths (q+1) | chosen (hold w) x a b} := by
  simp only [chosen,pair_iff x a,Set.ofPred_exists]
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
    (pair_meas x a i j).inter (s₂ := {w : Paths (q+1) | Rand (hold w x j) = b}) ?_
  simp only [hold,Nat.floor_natCast]
  exact measurableSet_eq_fun ((measurable_of_finite Rand).comp (Strong.read_point j x))
    measurable_const

end
end Gacs.Paper.Seven
