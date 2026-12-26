module

public import Gacs.Paper.S17.FamilyTime

/-! G → F. Sum the actual marking and extinction charges starting with the outermost root of the protected strip. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Gap15.Fields A}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ}

variable {j : Bool}

/-- Coordinate zero is the physical pitch, with either
direction toward the center. -/
theorem ray_zero (s : Level) (y : ℤ) (j : Bool) : (ray s y j).place 0 = y := by
  simp [ray]

namespace RimTests
variable (w : RimTests A o y j a b)
    (d : Protocol p) (law : p.writes) (clk : ClearClock p Boundary.clearDelay)
    (orders : germOrders A)
include w d law clk orders

/-- Once the marking allowance has passed, a single new
absence forces extinction within this root's Die allowance.
This remains valid if the target later becomes occupied. -/
theorem lastPortion (limit : q ≤ 75) :
    volume {z | z ∈ beforeExtinction p (ray s y j) o a b (q+1) ∧
        afterCharge p (ray s y j) o a b q z} ≤ ENNReal.ofReal (killTime s q) := by
  apply priceDiameter
  rintro x ⟨⟨k,_⟩,u,warm,past,paid⟩ z ⟨⟨_,no⟩,_⟩
  by_contra! h
  apply no
  have zz : x.toNNReal+killTime s q ≤ z.toNNReal := by
    rw [← NNReal.coe_le_coe,NNReal.coe_add,Real.coe_toNNReal _ (missedTime k).1]
    exact h.le.trans (Real.le_coe_toNNReal z)
  rw [ray_zero] at k
  exact (w.extinct d law clk orders past limit warm paid k.2).restrict zz le_rfl

/-- Every missed date belongs to a class already considered
or to one of the two charged portions for the new class. -/
theorem price (limit : q ≤ 76) :
    volume (beforeExtinction p (ray s y j) o a b q) ≤
      ENNReal.ofReal ((familyPrice q:ℝ)*s.high) := by
  induction q with
  | zero =>
    have e : beforeExtinction p (ray s y j) o a b 0 = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      exact fun t h => h.2 (fun _ k => (Nat.not_lt_zero _ k).elim)
    rw [e,measure_empty]
    exact bot_le
  | succ n ih =>
    let r := ray s y j
    let base := beforeExtinction p r o a b n
    let all := beforeExtinction p r o a b (n+1)
    let M := {z | z ∈ all ∧ gone p r o a b z.toNNReal n ∧ ¬afterCharge p r o a b n z}
    let D := {z | z ∈ all ∧ afterCharge p r o a b n z}
    have cover : all ⊆ base ∪ M ∪ D := by
      intro z e
      by_cases charged : afterCharge p r o a b n z
      · exact Or.inr ⟨e,charged⟩
      by_cases old : gone p r o a b z.toNNReal n
      · exact .inl (.inr ⟨e,old,charged⟩)
      exact .inl (.inl ⟨e.1,old⟩)
    have fee := (measure_union_le base M).trans
      (add_le_add (ih (by omega)) (firstPortion p r o a b n))
    refine (measure_mono cover).trans ((measure_union_le _ D).trans
      ((add_le_add fee (w.lastPortion d law clk orders (by omega : n ≤ 75))).trans ?_))
    repeat rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (nextPrice s n)

end RimTests

end
end Gacs.Paper.Seventeen.Locus
