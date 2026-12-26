module

public import Gacs.Paper.Frontier.DuetLeads

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Gap15.Fields A}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ}

variable {j : Bool}

namespace RimTests
variable (w : RimTests A o y j a b)
    (d : Protocol p) (law : p.writes) (clk : ClearClock p Boundary.clearDelay)
    (orders : germOrders A)
include w d law clk orders


/-- One extra look-ahead payment for each of the two pieces of
each ancestral class. The classes need not be measurable. -/
theorem visitPrice (l : Time) (limit : q ≤ 76) :
    volume (leads l (beforeExtinction p (ray s y j) o a b q)) ≤
      ENNReal.ofReal ((familyPrice q:ℝ)*s.high + 2*q*l) := by
  induction q with
  | zero =>
    have e : beforeExtinction p (ray s y j) o a b 0 = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      exact fun t h => h.2 (fun _ k => (Nat.not_lt_zero _ k).elim)
    simp [e,leads]
  | succ n ih =>
    let r := ray s y j
    let base := beforeExtinction p r o a b n
    let all := beforeExtinction p r o a b (n+1)
    let M := {z | z ∈ all ∧ gone p r o a b z.toNNReal n ∧ ¬afterCharge p r o a b n z}
    let D := {z | z ∈ all ∧ afterCharge p r o a b n z}
    have cover : leads l all ⊆ leads l base ∪ leads l M ∪ leads l D := by
      rintro u ⟨z,e,k,dz⟩
      by_cases charged : afterCharge p r o a b n z
      · exact .inr ⟨z,⟨e,charged⟩,k,dz⟩
      by_cases old : gone p r o a b z.toNNReal n
      · exact .inl (.inr ⟨z,⟨e,old,charged⟩,k,dz⟩)
      exact .inl (.inl ⟨z,⟨e.1,old⟩,k,dz⟩)
    have fee := (measure_union_le (leads l base) (leads l M)).trans
      (add_le_add (ih (by omega)) (firstLeads l p r o a b n))
    refine (measure_mono cover).trans ((measure_union_le _ (leads l D)).trans
      ((add_le_add fee (w.lastLeads d law clk orders l (by omega : n ≤ 75))).trans ?_))
    repeat rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [nextPrice s n]

end RimTests

end
end Gacs.Paper.Seventeen.Locus

