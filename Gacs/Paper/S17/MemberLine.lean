module

public import Gacs.Paper.S17.WeakStart
public import Gacs.Paper.S17.OldColumn

/-! G → 16.1 step 3. Follow only the present, nonstraddling part of a supporting row toward a protected position. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Gap15.Fields A}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ}

/-- Enough room from both period cuts for n sibling moves. -/
def away (c : Cell s) (n : ℕ) := n < c.age.val ∧ c.age.val + n < s.U - 1

/-- A sibling in reach of the current work period's interior
is another member. Each lateral step costs one age of clearance. -/
theorem next_member {c d : Cell s} {j : Bool} (mem : c.kind = .member)
    (young : away c (i+1)) (inner : innerAddr s (c.addr.val + sign j))
    (legal : Twelve.legal d.toHead) (kin : siblings c d j) :
    d.kind = .member ∧ d.addr.val = c.addr.val + sign j ∧ away d i := by
  unfold away at young ⊢
  rcases kin.2.2.1 with ⟨phase,eq,role,_⟩|cross
  · have h : d.kind ≠ .germ := fun e => by have := role.mpr e; simp [mem] at this
    rcases Gap15.cases_live kin.2.1 h with m|⟨k,arm⟩
    · refine ⟨m,eq,?_⟩
      unfold common layer at phase
      omega
    · rw [←eq] at inner
      exact False.elim ((placed 0 _ legal).2 k arm ((inner_iff 0 d.toHead).mpr inner))
  have r := cross.crossing
  unfold straddle cutPair at r
  omega

/-- Directed steps cannot leave the inner addresses between
two inner positions. A nontrivial step never claims the outer end. -/
theorem inward {c : Cell s} {j : Bool}
    (d : innerAddr s c.addr.val)
    (g : innerAddr s (c.addr.val + ((i+1:ℕ):ℤ) * sign j)) :
    innerAddr s (c.addr.val + sign j) ∧ ¬endCell j c.toHead := by
  have exactI : index c.toHead = c.addr.val := Int.emod_eq_of_lt d.1 d.2
  unfold endCell
  rw [exactI]
  cases j <;> simp [innerAddr,sign,endAddr] at d g ⊢ <;> omega

/-- An actual member at or within n signed pitches of its
destination. This keeps the unwrapped address and physical origin. -/
structure RunTo (A : Scene s S D) (o x y : ℤ) (t : Time) (j : Bool) (n : ℕ) : Prop where
  member : belonging A o x t
  inner : innerAddr s (addrAt A ⟨x,t⟩)
  reaches : y = x + ((n:ℤ)*sign j)*s.B
  inside : innerAddr s (addrAt A ⟨x,t⟩+(n:ℤ)*sign j)
  cut : away (atCell A ⟨x,t⟩) n

variable {j : Bool}

/-- Signed horizontal progress gives the stated physical
distance for either orientation. -/
theorem RunTo.distance (r : RunTo A o x y t j i) : |x-y| = (i:ℤ)*s.B := by
  rw [r.reaches]
  cases j <;> simp [sign]

end
end Gacs.Paper.Seventeen.Locus
