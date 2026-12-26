module

public import Gacs.Paper.S08.Commute

/-! Figure 6 and the meaning of the three fields in 8.10.
The reference row at age n is computed by the original transition
after n synchronous steps. -/

@[expose] public section

namespace Gacs.Paper.Eight

open scoped Classical
noncomputable section

variable {S : Type} {U : ℕ} {x y : ℤ} {m n : ℕ}

def close (t : ℤ → ℕ) := ∀ x y, linked x y → t x ≤ t y + 1

/-- A neighbor whose effective age is at most one step away
looks non-lagging modulo U exactly when it is not behind. -/
theorem relative (size : 2 < U) (a : m ≤ n+1) (b : n ≤ m+1) :
    0 ≤ amod ((n : ZMod U) - (m : ZMod U)) ↔ m ≤ n := by
  rcases lt_trichotomy m n with l|rfl|r
  · rw [show n = m+1 by omega,Nat.cast_succ,add_sub_cancel_left,amod_one size]
    exact iff_of_true zero_le_one (by omega)
  · simp [amod_zero]
  · rw [show m = n+1 by omega,Nat.cast_succ,sub_add_eq_sub_sub,sub_self,zero_sub,amod_neg_one size]
    omega

variable (Tr : Transition S) (U : ℕ) (ξ : Config ℤ S) (z : S)

def record (x : ℤ) (n : ℕ) : Cell S U :=
  (evolve Tr ξ n x,if n = 0 then z else evolve Tr ξ (n-1) x,n)

def profile (t : ℤ → ℕ) : Config ℤ (Cell S U) := fun x => record Tr U ξ z x (t x)

def seed (U : ℕ) (ξ : Config ℤ S) (z : S) : Config ℤ (Cell S U) := fun x => (ξ x,z,0)

/-- Age zero places the original state in Cur and the chosen
zero symbol in Prev, with the clock zero everywhere. -/
theorem start_profile : profile Tr U ξ z (fun _ => 0) = seed U ξ z := by
  funext x
  simp only [profile,record,seed,evolve,ite_true,Nat.cast_zero]

/-- A non-lagging neighbor at the same or next age supplies
the reference symbol at the center's effective age. This also
works when the next age wraps to zero modulo U. -/
theorem correct_view (size : 2 < U) (x y : ℤ) (l : m ≤ n) (r : n ≤ m+1) :
    view (record Tr U ξ z x m) (record Tr U ξ z y n) = evolve Tr ξ m y := by
  rcases Nat.eq_or_lt_of_le l with rfl|lt
  · simp [view,record,Age,Cur]
  · rw [show n = m+1 by omega]
    simp only [view,record,Age,Prev,Nat.cast_succ,ite_eq_right (advance_ne size _),
      Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]

variable {U : ℕ} {t : ℤ → ℕ}

/-- On a profile the test for an individual direction is
the true order of the corresponding effective ages. -/
theorem profile_ahead (size : 2 < U) (a : close t) (e : linked x y) :
    ahead (profile Tr U ξ z t x) (profile Tr U ξ z t y) ↔ t x ≤ t y :=
  relative size (a x y e) (a y x (linked_symm e))

/-- In Figure 6 a free site is precisely a local minimum of the
effective age, ties included. -/
theorem profile_free (size : 2 < U) (a : close t) (x : ℤ) :
    x ∈ free (march Tr U) (profile Tr U ξ z t) ↔ t x ≤ t (x-1) ∧ t x ≤ t (x+1) := by
  rw [free_iff _ size,allowed,profile_ahead _ _ _ size a (Or.inl rfl),
    profile_ahead _ _ _ size a (Or.inr rfl)]

/-- The update of a free site computes the next reference
symbol, copies the previous one and increments the same clock. -/
theorem profile_advance (size : 2 < U) (a : close t)
    (f : x ∈ free (march Tr U) (profile Tr U ξ z t)) :
    nextRow (march Tr U) (profile Tr U ξ z t) x = record Tr U ξ z x (t x+1) := by
  obtain ⟨l,r⟩ := (profile_free Tr ξ z size a x).mp f
  rw [free_advance _ size f]
  unfold advance profile
  rw [correct_view Tr U ξ z size _ _ l (a _ _ (linked_symm (Or.inl rfl))),
    correct_view Tr U ξ z size _ _ r (a _ _ (linked_symm (Or.inr rfl)))]
  simp only [record,Age,Cur,evolve,nextRow,triple,Nat.cast_succ,Nat.succ_ne_zero,ite_false,
    Nat.add_sub_cancel]

end
end Gacs.Paper.Eight
