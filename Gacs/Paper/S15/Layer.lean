module

public import Gacs.Paper.S15.Price

/-! The directly affected fragment in the
cost estimate of p.148. Fifteen adjacent members
with exposed ends, no outer cells. Test just
the asserted Purge and Watch-depth calculation.
The row records the projected death output. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)

def expires (z : ℤ) := 264*(8-z.natAbs)
def survives (n : ℕ) (z : ℤ) := n < expires z

variable {s : Level} (a : Age s) (n : ℕ) (z : ℤ)

def strip : Cell s :=
  let i := tile a delta (z+9)
  if survives n z then i else kill i

def atStrip := atBody (strip a n) z

/-- The initial fragment has 15 sites and
loses one layer at each end every 264 steps. -/
theorem inside_strip : survives n z ↔ n/264 + z.natAbs < 8 := by
  unfold survives expires
  omega

/-- The live cells have legal, consecutive
member addresses strictly inside one colony. -/
theorem in_strip (h : survives n z) :
    (strip a n z).kind = .member ∧ (strip a n z).addr.val = z+9 ∧
      (∀ j, ¬endCell j (strip a n z).toHead) ∧ valid (strip a n z) := by
  have b := (inside_strip n z).mp h
  have p := (stages s).1
  have r : residueAt s (z+9) = z+9 := Int.emod_eq_of_lt (by omega) (by omega)
  unfold strip
  rw [ite_eq_left h]
  have f := tile_data a delta (z+9)
  refine ⟨rfl,f.1.trans r,?_,f.2.2.1⟩
  intro j
  unfold endCell index
  rw [f.1,r,Int.emod_eq_of_lt (by omega) (by omega)]
  cases j <;> simp [endAddr] <;> omega

/-- Exactly the surviving portion of the
row is live. Finished sites are latent in this
projection. -/
theorem strip_live : (strip a n z).kind.live ↔ survives n z := by
  by_cases h : survives n z
  · simp [(in_strip a n z h).1,h,Kind.live]
  simp [strip,h,kill,Kind.live]

/-- Every adjacent pair of survivors is
still a sibling pair. -/
theorem strip_pair (j : Bool) (h : survives n z) :
    paired (atStrip a n z) j ↔ survives n (z+sign j) := by
  constructor
  · exact fun d => (strip_live _ _ _).mp d.2.2.1
  intro k
  have b := (inside_strip n z).mp h
  have p := (stages s).1
  have t : residueAt s (z+9) ≠ endAddr s j := by
    unfold residueAt
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    cases j <;> simp [endAddr] <;> omega
  have l := (tile_pair a delta _ _ t).2
  refine ⟨rfl,?_⟩
  change siblings (strip a n z) (strip a n (z+sign j)) j
  simp only [strip,ite_eq_left h,ite_eq_left k,show z+sign j+9 = z+9+sign j by ring]
  exact l

/-- Exactly the existing cells whose next
neighbor has already disappeared are exposed
on that side. -/
theorem strip_edge (j : Bool) (h : survives n z) :
    exposed (atStrip a n z) j ↔ ¬ survives n (z+sign j) := by
  have f := in_strip a n z h
  have k : ¬ legitimate (strip a n z) j := by
    simp [legitimate,f.1,Kind.extension,f.2.2.1]
  rw [exposed,strip_pair _ _ _ _ h]
  change (strip a n z).kind.live ∧ _ ∧ ¬ legitimate (strip a n z) j ↔ _
  simp [strip_live,h,k]

end
end Gacs.Paper.Fifteen
