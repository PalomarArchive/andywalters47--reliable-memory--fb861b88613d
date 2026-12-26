module

public import Gacs.Paper.Frontier.DuetEndClear

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Gap15.Fields A}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ}

variable {j : Bool}


/-- Start dates invalidated by an actual absence over the next l time units. -/
def leads (l : Time) (X : Set ℝ) : Set ℝ :=
  {u | ∃ z ∈ X, u ≤ z ∧ z ≤ u+l}

theorem priceLeads (E : Set ℝ) (l d : Time)
    (span : ∀ z ∈ E, ∀ x ∈ E, x ≤ z+d) :
    volume (leads l E) ≤ ENNReal.ofReal ((d:ℝ)+l) := by
  rw [← NNReal.coe_add]
  apply priceDiameter
  rintro u ⟨z,zE,_,zu⟩ v ⟨x,xE,vx,_⟩
  rw [NNReal.coe_add]
  linarith only [zu,vx,span z zE x xE]

theorem firstLeads (l : Time) (p : Gap15.Fields A) (r : Rim) (o : ℤ) (a b : Time) (q : ℕ) :
    volume (leads l {z | z ∈ beforeExtinction p r o a b (q+1) ∧
        gone p r o a b z.toNNReal q ∧ ¬afterCharge p r o a b q z}) ≤
      ENNReal.ofReal ((markTime s (q+1):ℝ)+l) := by
  apply priceLeads
  rintro w ⟨⟨dw,_⟩,g,_⟩ z ⟨⟨dz,_⟩,_,early⟩
  obtain ⟨p₀,k,_⟩ := missedTime dw
  by_contra! h
  apply early
  refine ⟨w.toNNReal,k.le,g,?_⟩
  rw [←NNReal.coe_le_coe,NNReal.coe_add,Real.coe_toNNReal _ p₀]
  exact h.le.trans (Real.le_coe_toNNReal z)

namespace RimTests
variable (w : RimTests A o y j a b)
    (d : Protocol p) (law : p.writes) (clk : ClearClock p Boundary.clearDelay)
    (orders : germOrders A)
include w d law clk orders

/-- Once the marking allowance has passed, a single new
absence forces extinction within this root's Die allowance.
This remains valid if the target later becomes occupied. -/
theorem lastLeads (l : Time) (limit : q ≤ 75) :
    volume (leads l {z | z ∈ beforeExtinction p (ray s y j) o a b (q+1) ∧
        afterCharge p (ray s y j) o a b q z}) ≤ ENNReal.ofReal ((killTime s q:ℝ)+l) := by
  apply priceLeads
  rintro x ⟨⟨k,_⟩,u,warm,past,paid⟩ z ⟨⟨_,no⟩,_⟩
  by_contra! h
  apply no
  have zz : x.toNNReal+killTime s q ≤ z.toNNReal := by
    rw [← NNReal.coe_le_coe,NNReal.coe_add,Real.coe_toNNReal _ (missedTime k).1]
    exact h.le.trans (Real.le_coe_toNNReal z)
  rw [ray_zero] at k
  exact (w.extinct d law clk orders past limit warm paid k.2).restrict zz le_rfl

end RimTests

end
end Gacs.Paper.Seventeen.Locus

