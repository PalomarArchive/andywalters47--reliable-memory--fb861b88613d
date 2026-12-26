module

public import Gacs.Paper.S17.RealAddresses

/-! 17.2 → whole colony on early return. Trace a straight rooted line along each physical flank to its old shoulder. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground atCell)
open Gap15 (Protocol ClearClock near loadAt)
variable {s : Level} {S D : Type} {A : Scene s S D} {x y : ℤ} {Y : Set ℤ} {j : Bool}
    {a b u v d t : Time} {f : Gap15.Fields A} {q n : ℕ} {w : Purging A}
variable {o : ℤ} {rim : Rims s} {i : ℕ}

namespace OldRow
variable (h : OldRow A o rim a) (r : RepairInterval A (rimSpace A o) a t)
    (ab : a ≤ b) (bt : b ≤ t)
include h r ab bt

/-- Every original link internal to a surviving shoulder still joins
the same two members on the tested date. -/
theorem inside (k : i+1 < s.Q) (where₀ : i+1 < rim.L ∨ rim.R ≤ i) :
    member A (baseAt A o i) b ∧ member A (baseAt A o (i+1)) b ∧ joint A o b i := by
  have x₀ : baseAt A o i ∈ rimSpace A o := ⟨i,by omega,rfl⟩
  have y₀ : baseAt A o (i+1) ∈ rimSpace A o := ⟨i+1,k,rfl⟩
  have left := r.initial x₀ ((h.visible i (by omega)).mpr (by omega)) ab bt
  have right := r.initial y₀ ((h.visible (i+1) k).mpr (by omega)) ab bt
  refine ⟨left.live _ ⟨ab,le_rfl⟩,right.live _ ⟨ab,le_rfl⟩,?_⟩
  have pair : Gap15.neighborsAt A (baseAt A o i) true b := by
    refine r.glue _ x₀ true ?_ a b le_rfl bt left ?_ ?_
    · rwa [forward_site]
    · rwa [forward_site]
    unfold Gap15.neighborsAt
    rw [forward_site]
    exact h.links _ k where₀
  unfold Gap15.neighborsAt at pair
  rw [forward_site] at pair
  exact pair

/-- A line heading left from inside the opening includes every member
to its left, with every intervening link active on the same date. -/
theorem leftward (k : i < rim.R) (z : RimRoot A (rimSpace A o) a b false (baseAt A o i)) :
    ∀ l, l < i → member A (baseAt A o l) b ∧ joint A o b l := by
  induction i with
  | zero => exact fun _ e => (Nat.not_lt_zero _ e).elim
  | succ i ih =>
    have B := rim.inside
    intro l li
    cases z with
    | old _ orig _ =>
      have part := (h.visible (i+1) (by omega)).mp orig
      have w₀ := h.inside r ab bt (i:=l) (by omega) (.inl (by omega))
      exact ⟨w₀.1,w₀.2.2⟩
    | link _ _ _ pair prior =>
      rw [prior_site] at prior
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ li) with eq|lt
      · subst l
        unfold Gap15.neighborsAt at pair
        rw [prior_site] at pair
        exact ⟨prior.on.2,Thirteen.swap _ _ _ pair⟩
      exact ih (by omega) prior _ lt

/-- The right-facing line likewise includes every site up to the true
right end, with the links evaluated simultaneously. -/
theorem rightward (k : rim.L ≤ i) (z : RimRoot A (rimSpace A o) a b true (baseAt A o i)) :
    ∀ l, i ≤ l → l+1 < s.Q → member A (baseAt A o (l+1)) b ∧ joint A o b l := by
  intro l il lq
  induction il using Nat.decreasingInduction with
  | self =>
    cases z with
    | old _ orig _ =>
      have part := (h.visible l (by omega)).mp orig
      exact (h.inside r ab bt lq (.inr (by omega))).2
    | link _ _ _ pair next₀ =>
      unfold Gap15.neighborsAt at pair
      rw [forward_site] at next₀ pair
      exact ⟨next₀.on.2,pair⟩
  | of_succ i il ih =>
    cases z with
    | old _ orig _ =>
      have part := (h.visible i (by omega)).mp orig
      exact (h.inside r ab bt lq (.inr (by omega))).2
    | link _ _ _ _ next₀ =>
      rw [forward_site] at next₀
      exact ih (by omega) next₀

end OldRow

end
end Gacs.Paper.Seventeen
