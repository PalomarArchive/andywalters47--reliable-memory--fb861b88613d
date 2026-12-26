module

public import Gacs.Paper.S14.NoJoin

/-! Check the initial undamaged colony and the
delay qualifications in the end-lesion example.
Use the same consecutive-counter convention as
in §12 and the 2p-call Die procedure of §14.1. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

variable (s : Level)

/-- Before the flip every member in this colony
has its own address, and the entire colony is a
domain with common age zero and blank marks. -/
theorem initial_full :
    Thirteen.full (fun i : ℕ => undamaged s i) ∧
    ∀ i : ℕ, i < s.Q →
      (undamaged s i).age.val = 0 ∧ (undamaged s i).frozen = blank := by
  have a : ∀ i : ℕ, i < s.Q → (undamaged s i).addr.val = i := by
    intro i h
    have e := (tile_data (early s (decide ((i:ℤ) < 0))) 0 i).1
    exact e.trans (Int.emod_eq_of_lt (by omega) (by omega))
  have k : ∀ i : ℕ, (undamaged s i).age = early s false := by
    intro i
    simp [undamaged,tile,show ¬(i:ℤ) < 0 by omega]
  have d : domain true (fun i : ℕ => undamaged s i) s.Q := by
    refine ⟨fun _ _ => ⟨by simp [undamaged,tile,icy,jointCell],
      by simp [undamaged,tile,icy,jointCell]⟩,?_⟩
    intro i h
    have m : (undamaged s (i+1:ℕ)).addr.val = (undamaged s i).addr.val + sign true := by
      rw [a _ h,a _ (by omega)]; simp [sign]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,Or.inl ⟨age_link _ _ _ ((k _).trans (k _).symm) m,
      m,?_,?_,?_⟩,rfl,?_⟩
    all_goals simp [undamaged,tile,icy,jointCell,growthLink,gAgree]
  refine ⟨⟨d,?_⟩,fun i _ => ⟨congrArg Fin.val (k i),rfl⟩⟩
  intro i h
  unfold index
  rw [a _ h,Int.emod_eq_of_lt (by omega) (by omega)]

def atWait {p : ℕ} (g : ℕ → Bool) : ℕ → Counter p
  | 0 => loaded p
  | n+1 => (waitStep (g n) (atWait g n)).2

/-- Arbitrarily interrupting a freshly loaded
delay never makes it expire earlier. -/
theorem untouched {p : ℕ} (g : ℕ → Bool) (n : ℕ) (h : n < p) :
    p-n ≤ (atWait (p := p) g n).val := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    specialize ih (by omega)
    rw [atWait]
    simp only [waitStep,loaded]
    split_ifs <;> simp; omega

/-- Under any activation pattern, no fresh
timer with delay at least p₁ fires in the 2Δ
calls. This includes each branch that could
announce or execute Die. -/
theorem not_yet {p : ℕ} (g : ℕ → Bool) (q : p₁ ≤ p)
    (n : ℕ) (h : n < 2*delta) :
    (waitStep (g n) (atWait (p := p) g n)).1 = false := by
  have t : 2*delta < p₁ := by decide
  have a := untouched (p := p) g n (by omega)
  cases g n
  · exact (congrArg Prod.fst (cancel _))
  rw [← Bool.not_eq_true,fires]; omega

/-- On every member observed in this interval,
March is inert and the age is too low for Finish. -/
theorem no_other_clock (n : ℕ) (h : n < 2*delta) (i : ℤ) :
    (march (cleanObserve (afterHit s n) i) (continuous p₁ n)).1 =
      (afterHit s n i).cell ∧ ¬cut s (afterHit s n i).cell.age.val := by
  have t : 2*delta < p₁ := by decide
  have l := (first_action (p := p₁) (n := n) (by omega)).not.mpr (by omega)
  refine ⟨?_,?_⟩
  · simp [march,l,cleanObserve,atBody]
  · have p := binary_age s n i
    have f := stages s
    unfold cut
    omega

end
end Gacs.Paper.Fourteen
