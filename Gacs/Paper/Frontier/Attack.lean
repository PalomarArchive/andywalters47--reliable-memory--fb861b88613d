module

public import Gacs.Paper.Frontier.Erasure

/-! G → E. Nonadjacency gives the physical displacement in §21.3. The contact race uses only visible occupied records and the actual §10 creator clause. -/

@[expose] public section

namespace Gacs.Paper.Frontier

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

open Fifteen
namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d)

variable {j} {x : ℤ} {v t : Time} {b : j.Loss x v}

namespace Removal
variable (r : Removal b)

def aim := !r.dir
def head := SelfOrg.offset r.aim x r.source

/-- The oriented sender is strictly to the left of its
victim by more than one and less than two body lengths.
These distances come from the actual §10 input. -/
theorem reach : -3*(j.M.B:ℤ) < r.head ∧ r.head < 0 := by
  have e := r.fromSide
  have y := abs_lt.mp b.near
  have w : separated j.M.L.vacancy j.M.B (atTime j.h r.when) :=
    j.ground.regular.legal r.when
  have z := e.2.2.1
  have k := r.missed
  unfold head aim SelfOrg.offset
  cases h : r.dir
  · simp only [h,Ten.nearSide,Ten.shift,Bool.false_eq_true,ite_false] at z k
    have f := w r.source b.y e.2.1 e.1 z.2
    simp only [Bool.not_false,ite_true]
    omega
  · simp only [h,Ten.nearSide,Ten.shift,ite_true] at z k
    have f := w b.y r.source e.1 e.2.1 z.1
    simp only [Bool.not_true,Bool.false_eq_true,ite_false]
    omega

/-- Exactly the survival required only until the tile is
hit, the observation ends or the contact deadline expires. -/
def survives (t : Time) :=
  ∀ a, v ≤ a → a ≤ t → a ≤ v+look p.base.plan j.n → j.present r.source a

/-- A sender still on screen at the loss date must itself be
outside the tile or there was no trailing gap. -/
theorem outside (g : trailing (shown p.orbit) j.w j.n x v t)
    (h : r.survives t) : r.head ≤ -(j.M.B:ℤ) := by
  by_contra! e
  have k : |r.head| < (j.M.B:ℤ) :=
    abs_lt.mpr ⟨e,r.reach.2.trans_le (by positivity)⟩
  rw [head,offset_abs] at k
  exact g.2.2 _ le_rfl g.1 ⟨r.source,_,k,j.display.mpr ⟨h v le_rfl g.1 le_self_add,rfl⟩⟩

/-- In the interference case the creator is on the side
away from the attacker. The §10 creator clause provides its
actual occupancy at the common creation instant. -/
theorem creator {z : ℤ} {u : Time}
    (hi : v ≤ u) (lo : u ≤ v+look p.base.plan j.n)
    (g : Ten.creatorAt j.M.L j.M.Tr j.M.B j.h z j.M.P.lower u r.aim) :
    visit (shown p.orbit) j.w j.n x r.aim v (v+look p.base.plan j.n)
      (SelfOrg.offset r.aim x z + (j.M.B:ℤ)) := by
  have e := g.2
  refine ⟨u,_,_,hi,lo,?_,j.display.mpr ⟨e,rfl⟩⟩
  cases h : r.aim <;> simp [SelfOrg.offset,Ten.shift] <;> ring

end Removal
end Stage

end
end Gacs.Paper.Frontier
