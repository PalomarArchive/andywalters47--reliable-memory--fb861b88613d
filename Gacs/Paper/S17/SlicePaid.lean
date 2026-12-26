module

public import Gacs.Paper.S17.RimPrice

/-! G → F. Price each physical absence in a protected short outer window, with a terminal member up to thirty-two pitches inside the target. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Gap15.Fields A}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ}

variable {j : Bool}

/-- The quoted tariffs cover every root class and the four
upper dwells used at the start to see older letters. -/
theorem tariffRoom (k : ℕ) (h : k ≤ 32) :
    familyPrice (k+healSpan+1)+4 ≤ tariff k := by
  rw [show healSpan=43 by decide,tariff]
  split
  · subst k
    decide
  calc
    _ ≤ familyPrice (32+43+1)+4 := by unfold familyPrice; gcongr
    _ ≤ _ := by decide

/-- Presence at one late date suffices. The earlier history
need not contain a single complete member row, an unbroken
clock or a grant schedule free of retries. -/
theorem bounds (d : Protocol p) (law : p.writes) (clk : ClearClock p Boundary.clearDelay)
    (orders : germOrders A) : sliceBound A := by
  intro o y j a b k w limit seen
  let n := k+healSpan+1
  have small : n ≤ 76 := by unfold n; rw [show healSpan=43 by decide]; omega
  have span := w.price d law clk orders small
  let X := beforeExtinction p (ray s y j) o a b n
  have sub : misses A o y a b ⊆ X ∪ Set.Ioc (a:ℝ) (beginRim s a:ℝ) := by
    intro z h
    rcases le_or_gt z (beginRim s a:ℝ) with early|late
    · exact .inr ⟨h.1.1,early⟩
    left
    have middle : z ∈ misses A o y (beginRim s a) b := ⟨⟨late,h.1.2⟩,h.2⟩
    refine ⟨by rwa [ray_zero],?_⟩
    intro all
    have age := missedTime middle
    have young := (geared s a).trans (age.2.1.trans_le age.2.2)
    obtain ⟨q,real⟩ := w.classify d clk orders (by omega) young le_rfl seen
    exact all q (Nat.lt_succ_of_le real.limited) k b age.2.2 le_rfl real
  refine (measure_mono sub).trans ((measure_union_le _ _).trans
    ((add_le_add_left span _).trans ?_))
  rw [Real.volume_Ioc,beginRim,NNReal.coe_add,add_sub_cancel_left]
  push_cast
  rw [←ENNReal.ofReal_add (by positivity) (by positivity),←add_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (by exact_mod_cast tariffRoom k limit) (by positivity))

end
end Gacs.Paper.Seventeen.Locus
