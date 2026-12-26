module

public import Gacs.Paper.Time19.Goal

/-! §20.2(5). Run a first-hit test on the canonical raw prefix only.
If no test fires, the selector stays open to the last admissible date.
No successful draw will use that default. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19
open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

variable {b : Bottom} (n : ℕ) (a : Time) (S : Finset ℤ)
  (test : Sample b → ℕ → Prop) (w : Sample b)

def prefixAt (i : ℕ) := Lift21.extend b S i (Lift21.read b S i w)
def hit (i : ℕ) := dated b.plan n a i ∧ test (prefixAt S w i) i
def stop :=
  if h : ∃ i, hit n a S test w i then (Nat.find h : Time)
  else a + 2 * upper b.plan.R (n+1)

theorem endDated : dated b.plan n a (a + 2 * upper b.plan.R (n+1)) := by
  refine ⟨add_le_add_right ?_ _,le_rfl⟩
  have t : 23*(upper b.plan.R n:ℝ) ≤ upper b.plan.R (n+1) :=
    (Eleven.step b.plan.large n).bigH
  rw [← NNReal.coe_le_coe]
  push_cast
  linarith [Nat.cast_nonneg (α:=ℝ) (upper b.plan.R n)]

theorem stopsDated : dated b.plan n a (stop n a S test w) := by
  rw [stop]
  split
  · rename_i h
    exact (Nat.find_spec h).1
  exact endDated n a

theorem firstHit {i : ℕ} (h : hit n a S test w i) : stop n a S test w ≤ i :=
  let ex : ∃ j, hit n a S test w j := ⟨i,h⟩
  (dite_eq_left ex).trans_le (Nat.cast_le.mpr (Nat.find_min' ex h))

theorem equalHit {v : Sample b} {i : ℕ} (same : Lift21.agrees S i w v) :
    hit n a S test w i ↔ hit n a S test v i := by
  have eq : Lift21.read b S i w = Lift21.read b S i v := by
    funext k x
    exact same k.val (Nat.le_of_lt_succ k.isLt) x.val x.property
  rw [hit,hit,prefixAt,prefixAt,eq]

theorem notLater {v : Sample b} (same : Lift21.agrees S (stop n a S test w) w v) :
    stop n a S test v ≤ stop n a S test w := by
  by_cases h : ∃ i, hit n a S test w i
  · have d : stop n a S test w = (Nat.find h : Time) := dite_eq_left h
    rw [d] at same ⊢
    exact firstHit n a S test v ((equalHit n a S test w same).mp (Nat.find_spec h))
  have d : stop n a S test w = a + 2 * upper b.plan.R (n+1) := dite_eq_right h
  rw [d]
  exact (stopsDated n a S test v).2

theorem stopsCausal {v : Sample b} (same : Lift21.agrees S (stop n a S test w) w v) :
    stop n a S test v = stop n a S test w := by
  have le := notLater n a S test w same
  exact le_antisymm le (notLater n a S test v (same.flip.cut le))

theorem actualHit (h : ∃ i, hit n a S test w i) :
    ∃ i, hit n a S test w i ∧ stop n a S test w = i ∧
      ∀ k, hit n a S test w k → i ≤ k :=
  ⟨Nat.find h, Nat.find_spec h, dite_eq_left h, fun _ => Nat.find_min' h⟩

end
end Gacs.Paper.Frontier.Time19
