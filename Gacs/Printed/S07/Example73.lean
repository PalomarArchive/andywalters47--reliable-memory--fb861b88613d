module

public import Gacs.Printed.S07.Proposition76

/-! Example 7.3 also follows by the same one-step calculation.
An exact input-output event is a question with every outcome
eligible. The beta tests cannot fail on held paths. -/

@[expose] public section

namespace Gacs.Printed.Seven
open Gacs Gacs.Paper

open MeasureTheory ProbabilityTheory
open Gacs.Strong (Word Triple Table Path Past Runs line localRow rowLaw Row mapLaw)
open scoped ENNReal Classical
noncomputable section

variable {q : ℕ}

inductive Exact (q : ℕ)
  | alpha (s : Word q) (r : Triple q)
  | beta (x : ℤ) (u : ℚ)

def exactAsk (s : Word q) (r : Triple q) : Question q where
  eligible _ := Set.univ
  desired z := {a | z = r ∧ a = s}
  sub _ := Set.subset_univ _

variable (P : Table q)

/-- The exact input and output condition is paid at the matrix
entry P(s,r), with no cost for other predecessor triples. -/
theorem exact_rate (s : Word q) (r : Triple q) :
    rateBound P (exactAsk s r) (ENNReal.ofReal (P.entry r s)) := by
  intro z
  simp only [exactAsk,probability,measure_univ,mul_one]
  by_cases eq : z = r
  · subst z
    have set : {a : Word q | r = r ∧ a = s} = {s} := by ext; simp
    rw [set,← Strong.atom_value P r s,Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  · have set : {a : Word q | z = r ∧ a = s} = ∅ := by ext; simp [eq]
    rw [set,measure_empty]
    exact zero_le

def exactTests : Tests (Paths q) (Exact q) where
  bound
    | .alpha s r => ENNReal.ofReal (P.entry r s)
    | .beta _ _ => 0
  unit
    | .alpha s r => ENNReal.ofReal_le_one.mpr (P.range r s).2
    | .beta _ _ => zero_le_one
  event
    | .alpha s r, V => if singleStep V then firstHit (exactAsk s r) V else ∅
    | .beta _ _, _ => ∅
  meas i V := by
    cases i with
    | alpha s r => dsimp only; split; exact first_meas _ _; exact MeasurableSet.empty
    | beta => exact MeasurableSet.empty
  empty i V e := by
    cases i with
    | alpha s r =>
      dsimp only
      split
      · exact Set.eq_empty_of_forall_notMem fun w hw => by
          obtain ⟨j,t⟩ := hw
          have mem := t.2.1.1
          unfold inside at mem
          rw [e] at mem
          contradiction
      · rfl
    | beta => rfl

/-- The beta condition of Example 7.3 always has empty event on
held discrete paths, at all nonnegative real times in particular
at every nonnegative rational time. -/
theorem beta_event (x : ℤ) (u : ℚ) (V : Rectangle) (t : Time) :
    (exactTests P).event (.beta x u) V =
      {w : Paths q | hold w x t ≠ hold w x ⌊t⌋₊} := by
  ext w
  exact iff_of_false (fun h => h) (fun ne => ne (held_discrete w x t))

/-- The predecessor in (7.8) can be read at the half step. -/
theorem half_read (w : Paths q) (x : ℤ) (n : ℕ) :
    triple (atTime (hold w) ((n:Time)+1/2)) x = localRow line w n x := by
  have e : ⌊(n:Time)+1/2⌋₊ = n := by
    rw [Nat.floor_eq_iff zero_le]
    exact ⟨le_self_add,add_lt_add_right (by norm_num) _⟩
  simp only [triple,atTime,hold,e,localRow,line]

/-- Equation (7.8) on the positive integer update at site x.
It specifies both the half-step predecessor and the new symbol. -/
theorem alpha_event (s : Word q) (r : Triple q) (x : ℤ) (n : ℕ) (w : Paths q) :
    w ∈ (exactTests P).event (.alpha s r) (col x n (n+1)) ↔
      triple (atTime (hold w) ((n:Time)+1/2)) x = r ∧ hold w x (n+1) = s := by
  have on : singleStep (col x n (n+1)) := ⟨rfl,n,rfl,Nat.cast_succ _⟩
  simp only [exactTests,ite_eq_left on,half_read,hold,Nat.floor_add_one
    (zero_le : (0:Time) ≤ n),Nat.floor_natCast]
  constructor
  · rintro ⟨j,_,⟨t,_⟩,hit⟩
    have := (inside_col _ _ _ _).mp t
    rw [show j = n by omega] at hit
    exact hit
  · intro h
    refine ⟨n,?_,⟨(inside_col _ _ _ _).mpr ⟨le_rfl,by omega⟩,Set.mem_univ _⟩,h⟩
    rintro j hj ⟨t,_⟩
    exact hj.not_ge ((inside_col _ _ _ _).mp t).1

/-- The exact local conditions of Example 7.3 satisfy (7.7) for
the infinite-line PCA on its canonical filtration. -/
theorem example73 {μ : Measure (Paths q)} [IsProbabilityMeasure μ]
    (h : PCA P (canonical μ) (natural ℤ q)) :
    Ordinary (exactTests P) μ (natural ℤ q).know := by
  apply ordinary h
  intro i V
  cases i with
  | beta => exact impossible _ _ _
  | alpha s r =>
    simp only [exactTests]
    split
    · exact first_paid _ _ (exact_rate P s r)
    · exact impossible _ _ _

end
end Gacs.Printed.Seven
