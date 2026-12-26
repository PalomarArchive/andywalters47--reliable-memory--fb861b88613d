module

public import Gacs.Paper.S13.Short

/-! Extending the member portion of Lemma 13.14
to multi-domains, including cuts. A protected outer
endpoint must reach a colony end before a member.
Until then its age increases by at most one per site. -/

@[expose] public section

namespace Gacs.Paper.Thirteen

open MeasureTheory Twelve
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {x y : Cell s} {j : Bool}

def step (x y : Cell s) (j : Bool) := siblings x y (!j) ∨ joinPieces x y (!j)
def toEnd (j : Bool) (x : Cell s) :=
  if j then (s.Q:ℤ)-1-index x.toHead else index x.toHead

/-- The distance in the colony from end j is zero
exactly at that end. -/
theorem toEnd_zero : toEnd j x = 0 ↔ endCell j x.toHead := by
  cases j <;> simp [toEnd,endCell,endAddr]; omega

/-- After a single sibling or protected-end step,
distance to the starting end increases by at most one,
including across a work-period boundary. -/
theorem step_dist (l : step x y j) :
    toEnd j y ≤ toEnd j x + 1 := by
  obtain ⟨a,b⟩ := (located 0 x.toHead).1
  obtain ⟨p,q⟩ := (located 0 y.toHead).1
  rcases l with k|k
  · by_cases m : endCell (!j) x.toHead
    · cases j <;> simp [endCell,endAddr,toEnd] at m ⊢ <;> omega
    · have e := (same_colony k).mpr m
      cases j <;> simp [sign,toEnd] at e ⊢ <;> omega
  · have e := k.1
    cases j <;> simp [endCell,endAddr,toEnd] at e ⊢ <;> omega

/-- From a signed arm, an inward step either remains
on the arm or arrives exactly at the end of the member
interval. -/
theorem arm_or_end (a : arm s j x.addr.val) (d : y.addr.val = x.addr.val+sign (!j)) :
    arm s j y.addr.val ∨ endCell j y.toHead := by
  have q := (stages s).1
  by_cases h : arm s j y.addr.val
  · exact Or.inl h
  right
  have u : innerAddr s y.addr.val := by
    cases j <;> simp [arm,sign,innerAddr] at a d h ⊢ <;> omega
  simp only [endCell,index,Int.emod_eq_of_lt u.1 u.2]
  cases j <;> simp [arm,sign,endAddr] at a d h ⊢ <;> omega

def approaching (j : Bool) (x : Cell s) (i : ℕ) :=
  x.kind.extension j ∧ 0 < x.age.val ∧ x.age.val ≤ s.stop+i

/-- A protected nongerm edge starts at its end or
is an active expansion arm pointing outward. -/
theorem first_reach (p : legitimate x j) (ng : x.kind ≠ .germ) :
    toEnd j x ≤ 0 ∨ approaching j x 0 := by
  by_cases e : endCell j x.toHead
  · exact Or.inl (toEnd_zero.mpr e).le
  obtain ⟨a,b⟩ := extension_here p e ng
  have z := stages s
  simp only [expanding,ite_eq_right ng,extension,growth] at b
  right
  exact ⟨a,by omega,by omega⟩

/-- Before the first colony end, crossing a cut
cannot occur on a path shorter than Q from an active
arm. This follows from the age margin in (12.3). -/
theorem approach_step {i : ℕ} (l : i < s.Q) (vx : valid x) (vy : valid y)
    (r : step x y j) (m : approaching j x i) (e : ¬endCell j y.toHead) :
    approaching j y (i+1) := by
  obtain ⟨b,a,k⟩ := m
  have z : x.kind ≠ .germ := by
    rcases b with f|f <;> simp [f]
  have u : x.age.val < s.U-1 := by unfold Level.U; omega
  rcases r with h|h
  · rcases h.2.2.1 with g|g
    · have d := g.2.1
      have w := (arm_or_end (side_of_extension vx b).1 d).resolve_right e
      have yk : y.kind ≠ .germ := fun f => z (g.2.2.1.mpr f)
      have v := extension_of_side vy h.2.1 yk w
      have c := (farther d (side_of_extension vy v).2).2
      have t : layer y x := g.1.elim (fun p => False.elim (lt_asymm p.1 c)) And.right
      unfold layer at t
      exact ⟨v,by omega,by omega⟩
    · have f := g.2
      simp only [straddle,cutPair] at f
      omega
  · have f := h.2.1
    rw [Bool.not_not] at f
    exact False.elim (e f)

end
end Gacs.Paper.Thirteen
