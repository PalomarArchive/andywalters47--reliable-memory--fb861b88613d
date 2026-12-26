module

public import Gacs.Paper.S19.Candidate

/-! D19.5 → §20.2. Direct inspection on the entire W₀ support,
with the actual margins queried by the attribution and repair proofs. -/

@[expose] public section

namespace Gacs.Paper.Nineteen
open MeasureTheory Eleven SelfOrg Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L : Layer} {h : History ℤ L.S} {x y z : ℤ}
    {a b t : Time} {i : ℕ}

/-- Every pitch of the colony has a collar of nine percent
of the upper width inside the amended inspection. -/
theorem test_interior (index : i < s.Q)
    (near : 100*|z-place s x i| ≤ 9*(s.next.B:ℤ)) :
    z ∈ Ten.I s.next.B x false := by
  have width : (0:ℤ) < s.next.B := by exact_mod_cast (limits s.next).2.1
  have low : 0 ≤ (i:ℤ)*s.B := by positivity
  have bound : (i:ℤ)*s.B ≤ (s.Q:ℤ)*s.B := by gcongr
  rw [Ten.in_I]
  unfold place at near
  rw [abs_eq_max_neg] at near
  simp only [Bool.false_eq_true, ite_false]
  rw [(limits s).1,Nat.cast_mul] at near width ⊢
  omega

/-- Five pitches of transition tests around the four percent
inspection stay inside that same guard. -/
theorem test_band (index : i < s.Q)
    (on : 25*|y-place s x i| ≤ (s.next.B:ℤ))
    (small : |z-y| ≤ 5*(s.B:ℤ)) :
    z ∈ Ten.I s.next.B x false := by
  apply test_interior index
  have h := abs_sub_le z y (place s x i)
  have room : (210:ℤ)*s.B ≤ (s.next.B:ℤ) := by
    rw [(limits s).1]
    exact_mod_cast Nat.mul_le_mul_right s.B (stages s).1
  omega

/-- The full printed clearance always certifies the local test. -/
theorem unhurt_of_full
    (g : ∀ y, tested s x y → ∀ t ≤ a+3*s.high, a < t+Fifteen.splitT Fifteen.paidIsland s.high →
      h y t ∉ L.L.bad) : unhurt s L h x a :=
  fun _ k => g _ (direct_in_tested _ k)

/-- All points inspected by the amended candidate are really
in the paid spatial interval from its direct clear test. -/
theorem unhurt_of_direct (g : Ten.clear L.L s.next.B s.next.high h x a false)
    (low : a+Fifteen.splitT Fifteen.paidIsland s.high ≤ b+2*s.next.high)
    (high : b+3*s.high ≤ a+3*s.next.high) : unhurt s L h x b := by
  intro y i t l r hit
  apply g t _ ⟨y,i,hit⟩
  refine ⟨?_,l.trans high⟩
  have w := low.trans_lt (add_lt_add_left r _)
  rw [add_right_comm t] at w
  exact lt_of_add_lt_add_right w

end
end Gacs.Paper.Nineteen
