module

public import Gacs.Paper.Codec.Amplitude

/-! §19.1 on arbitrary, including malformed, old words. A broadcast syndrome, independent per-address correction and a final parity scan give exactly the existing decoder. -/

@[expose] public section

namespace Gacs.Paper.RS
open Matrix
noncomputable section
variable {K : Type} [Field K] {N n r t : ℕ}

open Polynomial
variable [DecidableEq K] (P : Points K N) (y : Block K N)

def sweep (r : ℕ) : Block K N := fun i => localTrial r (moment P y) (P.α i) (y i)

/-- Even a spurious or singular trial changes at most r positions.
Its monic locator has degree r regardless of the received word. -/
theorem sweep_bound (r : ℕ) : apart r y (sweep P y r) := by
  let f := compute r (moment P y)
  let q := ∑ j : Fin r, C (f j) * X ^ j.val
  let p := X^r + q
  have deg : p.natDegree = r := by
    cases r with
    | zero => simp [p,q]
    | succ r =>
      have h : q.natDegree ≤ r := by
        apply natDegree_sum_le_of_forall_le
        intro i _
        exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow _).le.trans (by omega))
      unfold p
      rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow];omega),natDegree_X_pow]
  have nz : p ≠ 0 := by
    intro bad
    rw [bad,natDegree_zero] at deg
    cases r with
    | zero => simp [p,q] at bad
    | succ r => omega
  have roots : Set.MapsTo P.α ↑(differences y (sweep P y r)) ↑p.roots.toFinset := by
    intro i d
    have e : test f (P.α i) = 0 := by
      by_contra a
      exact (differs_iff _).mp d (by rw [sweep,localTrial,ite_eq_right a])
    rw [Finset.mem_coe,Multiset.mem_toFinset, mem_roots nz]
    simpa only [IsRoot,p,q,eval_add,eval_finsetSum,eval_mul,eval_pow,eval_X,eval_C,
      add_comm] using (show (∑ j : Fin r, f j * P.α i ^ j.val) + P.α i ^ r = 0 from e)
  have count := Finset.card_le_card_of_injOn _ roots P.distinct.injOn
  exact count.trans ((Multiset.toFinset_card_le _).trans ((card_roots' p).trans deg.le))

def cleanTrials (t : ℕ) := (Finset.range (t+1)).filter fun r =>
  ∀ j : Fin (2*t), moment P (sweep P y r) j.val = 0

def distributed (t : ℕ) :=
  if h : (cleanTrials P y t).Nonempty then
    sweep P y ((cleanTrials P y t).min' h) else y

/-- This implementation need not count roots, collect their indices
or use an oracle for the number of errors. The equality covers every
received word, including inputs outside the guaranteed radius. -/
theorem distributed_exact (t : ℕ) : distributed P y t = repair P y t := by
  rw [distributed]
  split
  next h =>
    let a := (cleanTrials P y t).min' h
    have m : a ∈ cleanTrials P y t := Finset.min'_mem _ h
    rw [cleanTrials,Finset.mem_filter,Finset.mem_range] at m
    have ok : valid P t (sweep P y a) := fun j e => m.2 ⟨j,e⟩
    exact (repair_correct ok (le_trans (sweep_bound P y a) (Nat.le_of_lt_succ m.1))).symm
  next h =>
    rw [repair]
    split
    next g =>
      obtain ⟨a,m⟩ := g
      rw [trials,Finset.mem_filter,Finset.mem_range] at m
      have ok : valid P t (candidate P y a) := fun j e => m.2.2.2 ⟨j,e⟩
      have close : apart t y (candidate P y a) :=
        (Finset.card_le_card (candidate_changes P y a)).trans
          (m.2.2.1.le.trans (Nat.le_of_lt_succ m.1))
      apply (h ?_).elim
      refine ⟨(differences y (candidate P y a)).card,?_⟩
      rw [cleanTrials,Finset.mem_filter,Finset.mem_range]
      refine ⟨Nat.lt_succ_of_le close,fun j => ?_⟩
      rw [show sweep P y (differences y (candidate P y a)).card = candidate P y a from
        funext (trial_at ok close)]
      exact ok _ j.isLt
    next => rfl

end
end Gacs.Paper.RS
