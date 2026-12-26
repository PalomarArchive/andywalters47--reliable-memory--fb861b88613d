module

public import Gacs.Paper.S14.Sync
public import Gacs.Paper.S15.Running

/-! G → 16.4(3) → 16.5. Charge the two printed delay links directly at the March invocation. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

namespace TraceClock
variable {s : Level} {x y : Cell s} {j : Bool}

/-- Part 3.1 of Lemma 16.4. A sibling preventing the actual
March test must be younger, or equally old and nearer the
center. The two forms of delay are charged in the same units. -/
theorem obstructed (m : x.kind ≠ .germ)
    (a : 0 < x.age.val) (z : x.age.val < s.U-1)
    (f : siblings x y j) (b : ¬siblings (plus x) y j) :
    y.addr.val = x.addr.val + sign j ∧
    (y.age.val < x.age.val ∨ (x.age = y.age ∧ ahead y x)) := by
  have no : ¬splitWork x y j := by
    intro u
    rcases u.2 with ⟨_,d,e⟩|⟨_,d,e⟩ <;> omega
  obtain ⟨k,r,g,t,v⟩ := f
  obtain ⟨c,e,h,u,w⟩ := g.resolve_right no
  refine ⟨e,?_⟩
  by_contra! o
  have l : common (plus x) y := by
    have q := (plus_age z).1
    rcases c with ⟨i,p⟩|⟨i,p⟩
    · exact Or.inl ⟨i,by unfold layer at *; omega⟩
    · right
      refine ⟨i,?_⟩
      have neq : x.age ≠ y.age := fun eq => o.2 eq i
      have ne : x.age.val ≠ y.age.val := fun eq => neq (Fin.ext eq)
      unfold layer at *
      omega
  exact b ⟨k,r,Or.inl ⟨l,e,h,u,w⟩,t,fun a => (m a).elim⟩

/-- Rank is twice age plus distance in colony coordinates.
A lower neighbor may be one site further from the center. -/
def level (x : Cell s) : ℤ := 2*(x.age.val:ℤ)+centerDist x

/-- Either type of obstruction strictly decreases this rank. -/
theorem shorter (m : x.kind ≠ .germ) (a : 0 < x.age.val)
    (z : x.age.val < s.U-1) (f : siblings x y j)
    (b : ¬siblings (plus x) y j) : level y < level x := by
  obtain ⟨e,h⟩ := obstructed m a z f b
  rcases h with h|⟨d,t⟩
  · unfold level centerDist
    rw [e]
    have bound := abs_add_le (x.addr.val-center s) (sign j)
    rw [show x.addr.val+sign j-center s = x.addr.val-center s+sign j by ring]
    have r : |sign j| = 1 := by cases j <;> decide
    rw [r] at bound
    omega
  · unfold level
    rw [d]
    exact add_lt_add_right t _

/-- The damaged zero waiting state starts one step behind
a full timer. This pays for the first reload as well. -/
def phase (w : Counter p₁) : ℕ := if w.val = 0 then 0 else p₁+1-w.val

/-- The entire within-dwell phase fits in one rank unit. -/
theorem phase_le (w : Counter p₁) : phase w ≤ p₁ := by
  unfold phase; split <;> omega

def rank (x : Cell s) (w : Counter p₁) : ℤ := level x*p₁ + phase w

/-- A blocked call reloads, an unblocked call advances,
and an ordinary countdown gains exactly one unit. -/
theorem payment (u : Ten.Input (Cell s)) (w : Counter p₁)
    (v : Bool → Counter p₁) (m : u.center.kind ≠ .germ)
    (a : 0 < u.center.age.val) (z : u.center.age.val < s.U-1)
    (f : u.center.frozen.val = 0) :
    let cost := rank (march u w).1 (march u w).2
    rank u.center w < cost ∨
      ∃ j, paired u j ∧ ¬siblings (plus u.center) (u.side j) j ∧
        rank (u.side j) (v j) < cost := by
  have lim := phase_le w
  by_cases h : w.val = 1
  · have t : (waitStep true w).2 = loaded p₁ := by simp [waitStep,h]
    have due := (fires _).mpr h
    have e : phase (loaded p₁) = 1 := by decide
    by_cases o : mayMarch u
    · left
      have adv : level (plus u.center) = level u.center + 2 := by
        unfold level
        rw [(plus_age z).1]
        change 2*(↑(u.center.age.val+1):ℤ)+centerDist u.center = _
        omega
      simp only [march,due,o,and_self,ite_true,rank,t,e,adv]
      simp only [p₁,p₀] at *
      omega
    · have fail : ∃ j, paired u j ∧ ¬siblings (plus u.center) (u.side j) j := by
        by_contra! k
        exact o ⟨f,z,fun j g l => Or.inl (k j ⟨g,l⟩)⟩
      obtain ⟨j,g,l⟩ := fail
      right
      refine ⟨j,g,l,?_⟩
      have drop := shorter m a z g.2 l
      have max := phase_le (v j)
      simp only [march,o,and_false,ite_false,rank,t,e]
      simp only [p₁,p₀] at *
      omega
  left
  have pay : phase w < phase (waitStep true w).2 := by
    have := w.isLt
    unfold phase waitStep
    simp only [Bool.not_true,Bool.false_or,decide_eq_true_eq]
    split_ifs <;> simp_all only [loaded,p₁,p₀] <;> omega
  simp only [march,fires,h,false_and,ite_false,rank]
  omega

end TraceClock

end
end Gacs.Paper.Gap15
