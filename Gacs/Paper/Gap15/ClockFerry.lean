module

public import Gacs.Paper.Gap15.ClockCommit

/-! G · §16.4 → §20.2. Cross a single interrupted span using an earlier paid physical event. Pay for elapsed time and the observed loss of age and position, including any live countdown at the far end. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}


def crossingFee (gap back side : ℕ) := gap + p₁ * back + Seventeen.linkPrice * side

theorem Timed.bridge {gap back side : ℕ}
    (path : Timed r h a i k d) (early : i.t ≤ j.t)
    (last : j.t + (n:Time)*s.high ≤ i.t + (gap:Time)*s.high)
    (loss : age r h i k ≤ age r h j l + back)
    (moved : radius r h i ≤ radius r h j + side) :
    Reserved r h a j l (d + crossingFee gap back side) n := by
  obtain ⟨c,price,route⟩ := path
  intro q _ level dist later done
  refine ⟨_,?_,.step route (.exception gap) (early.trans later) (done.le.trans last)⟩
  rw [level,dist]
  exact Nat.add_le_add price (Nat.add_le_add
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)
    (Nat.mul_le_mul_left _ (by omega)))

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)

def aboard (o : ℤ) (i : Event) (a b : Time) (k l back : ℕ) :=
  ∀ x v, a ≤ v → j.fresh a v → v ≤ b → resident j.r j.h o ⟨x,v⟩ → calm (headAt j.r j.h ⟨x,v⟩) →
    age j.r j.h i k ≤ age j.r j.h ⟨x,v⟩ l + back

theorem bridge_at {o : ℤ} {r₀ : Time} {gap back side : ℕ}
    (path : Timed j.r j.h r₀ i k d) (early : i.t ≤ a)
    (last : a + (initialFee:Time)*j.s.high ≤ i.t + (gap:Time)*j.s.high)
    (distance : radius j.r j.h i ≤ side)
    (loss : j.aboard o i a b k l back)
    {f : Time → ℕ} (price : ∀ t, d + crossingFee gap back side ≤ f t) :
    j.boundary o r₀ a b l f := by
  intro x t first low hi now soft
  refine Reserved.weaken (path.bridge (early.trans first) ?_
    (loss _ _ first low hi now soft) (distance.trans le_add_self)) (price _)
  have cost : 2 + j.calls x t ≤ initialFee := by
    have h : j.calls x t ≤ p₁+1 := (march_range _).2
    unfold initialFee;omega
  have lim := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cost) (zero_le : (0:Time) ≤ j.s.high)
  rw [Nat.cast_add,Nat.cast_ofNat,add_mul] at lim
  exact ((add_le_add_left low _).trans (by rw [add_assoc];exact add_le_add_right lim _)).trans last

end Stage

end
end Gacs.Paper.Frontier
