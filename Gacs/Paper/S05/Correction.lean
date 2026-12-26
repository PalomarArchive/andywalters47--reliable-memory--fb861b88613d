module

public import Gacs.Paper.S05.Hankel

/-! Gács Example 5.15, trial decoding on p. 49. Include
the zero-error trial (the empty system, or just checking
the received word). Require exactly ν distinct roots before
accepting a ν-error trial. Board #4001. -/

@[expose] public section

namespace Gacs.Paper.RS
noncomputable section

variable {K : Type} [Field K] [DecidableEq K] {N n t r : ℕ}
    (P : Points K N) (y : Block K N)

def positions (r : ℕ) := Finset.univ.filter fun i => test (compute r (moment P y)) (P.α i) = 0

def candidate (r : ℕ) := repairAt P (positions P y r) y

def passes (t r : ℕ) :=
  (hankel r (moment P y)).det ≠ 0 ∧ (positions P y r).card = r ∧
    ∀ j : Fin (2*t), moment P (candidate P y r) j.val = 0

instance (t r : ℕ) : Decidable (passes P y t r) := by unfold passes; infer_instance

def trials (t : ℕ) := (Finset.range (t+1)).filter (passes P y t)

def repair (t : ℕ) :=
  if h : (trials P y t).Nonempty then candidate P y ((trials P y t).min' h) else y

variable {P y} {c : Block K N}

/-- Trial evaluation at all N points finds exactly the
corrupted positions at the correct count. -/
theorem positions_exact (ok : valid P t c) (near : apart t y c) :
    positions P y (differences y c).card = differences y c := by
  ext i
  rw [positions,Finset.mem_filter,(locate ok near).2,test_zero]
  constructor
  · rintro ⟨_,j,e⟩
    have h : i = ((index (differences y c)) j).val := P.distinct e
    rw [h]
    exact (index _ j).property
  · intro e
    refine ⟨Finset.mem_univ _,(index (differences y c)).symm ⟨i,e⟩,?_⟩
    change P.α i = P.α ((index _) ((index _).symm ⟨i,e⟩)).val
    rw [Equiv.apply_symm_apply]

/-- At the true number of errors, the reconstructed word
is the transmitted word. -/
theorem candidate_exact (ok : valid P t c) (near : apart t y c) :
    candidate P y (differences y c).card = c := by
  rw [candidate,positions_exact ok near]
  exact known_errors ok (le_trans near (by omega))

/-- The true trial passes every check, including the
determinant test and all final parity equations. -/
theorem real_trial (ok : valid P t c) (near : apart t y c) :
    (differences y c).card ∈ trials P y t := by
  rw [trials,Finset.mem_filter,Finset.mem_range]
  refine ⟨Nat.lt_succ_of_le near,(locate ok near).1.ne_zero,?_,?_⟩
  · rw [positions_exact ok near]
  · intro j
    rw [candidate_exact ok near]
    exact ok j.val j.isLt

/-- A proposed correction cannot change any position
outside the trial root set. -/
theorem candidate_changes (P : Points K N) (y : Block K N) (r : ℕ) :
    differences y (candidate P y r) ⊆ positions P y r := by
  intro i diff
  by_contra no
  apply (differs_iff _).mp diff
  rw [candidate,repairAt,Pi.sub_apply,scatter,dite_eq_right no,sub_zero]

/-- Any earlier successful trial has already found the
same transmitted word. This justifies stopping at the
first success, even for a smaller candidate count. -/
theorem passing_trial (ok : valid P t c) (near : apart t y c)
    (pass : r ∈ trials P y t) : candidate P y r = c := by
  rw [trials,Finset.mem_filter,Finset.mem_range] at pass
  refine unique_correction (fun j h => pass.2.2.2 ⟨j,h⟩) ok ?_ near
  exact (Finset.card_le_card (candidate_changes P y r)).trans
    (pass.2.2.1.le.trans (Nat.le_of_lt_succ pass.1))

/-- The finite decoder corrects every pattern of at most
t arbitrary symbol replacements in a valid word. -/
theorem repair_correct (ok : valid P t c) (near : apart t y c) : repair P y t = c := by
  have ex : (trials P y t).Nonempty := ⟨_,real_trial ok near⟩
  rw [repair,dite_eq_left ex]
  exact passing_trial ok near (Finset.min'_mem _ ex)

def code (P : Points K (n + 2*t)) : BlockCode K (Block K n) (n + 2*t) where
  encode := transmit P
  decode y := takeInfo t (repair P y t)
  inverse := by
    intro s
    change takeInfo t (repair P (transmit P s) t) = s
    rw [repair_correct (transmit_valid P s) (by simp [apart,differences]),systematic]

/-- Example 5.15 achieves the claimed correction radius
using exactly 2t appended symbols, as required in 19.1. -/
theorem code_corrects (P : Points K (n + 2*t)) : corrects (code P) t := by
  intro s w e
  change takeInfo t (repair P w t) = s
  rw [repair_correct (transmit_valid P s) e,systematic]

end
end Gacs.Paper.RS
