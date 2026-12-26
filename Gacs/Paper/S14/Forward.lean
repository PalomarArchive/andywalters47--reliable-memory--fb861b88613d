module

public import Gacs.Paper.S14.Out

/-! What the offer and equal-age adaptation actually
give at the origin of an outward link. The parent
may advance once. Further advances, loss of the
Growth permission and end-of-cycle changes are
separate questions. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)

variable {s : Level} (u : Input (Actor s)) (j g : Bool)

/-- Offers by a legal cell move strictly away
from the parent colony's center. -/
theorem further (v : valid u.center.toCell)
    (o : offer u j g = some (ext g j))
    (i : Address s) (h : i.val = u.center.addr.val + sign j) :
    |u.center.addr.val-center s| < |i.val-center s| := by
  have a := (offered_addr u j g v o).2.1
  have q := (stages s).1
  cases j <;> simp only [arm,Bool.false_eq_true,ite_false,ite_true,sign,center] at a h ⊢
  · rw [abs_of_nonpos (by omega),abs_of_nonpos (by omega)]
    omega
  · rw [abs_of_nonneg (by omega),abs_of_nonneg (by omega)]
    omega

/-- Immediate realization of an actual offer gives
a legal new cell with the parent's age and color,
and a sibling link. The link survives even one age
advance by a geometrically unchanged parent if the
permission for Growth at a Member is retained. -/
theorem sibling_at_offer (v : valid u.center.toCell)
    (o : offer u j g = some (ext g j)) (x : Cell s) :
    ∃ i : Address s, i.val = u.center.addr.val + sign j ∧
    let a := animate x u.center.toCell (ext g j) i
    valid a ∧ a.age = u.center.age ∧ a.color = u.center.color ∧
    siblings a u.center.toCell (!j) ∧
    ∀ y : Cell s, y.addr = u.center.addr → y.kind = u.center.kind →
      y.color = u.center.color → u.center.age.val ≤ y.age.val →
      y.age.val ≤ u.center.age.val+1 → growthLink y a j → siblings a y (!j) := by
  obtain ⟨i,h,t⟩ := next_addr u j g v o
  have eq : u.center.addr.val = i.val+sign (!j) := by rw [reverse_sign,h]; ring
  have c := offered_compatible u j g o
  obtain ⟨r,age,color⟩ := animation x u.center.toCell (!j) eq c
  let a := animate x u.center.toCell (ext g j) i
  refine ⟨i,h,animate_valid x _ v (t _ rfl rfl),age,color,r,?_⟩
  intro y m k b il ir f
  have w : sameWork a u.center.toCell (!j) :=
    animation_work x _ (!j) eq c
  have ne : ext g j ≠ .germ := by cases g <;> simp [ext]
  exact advance w age.symm color.symm (fun z => ne (c.2.2.1.mpr z))
    (further u j g v o i h) m k b il ir r.1 r.2.1 (by simpa using f) (by change ext g j = .member → _; cases g <;> simp [ext])

end
end Gacs.Paper.Fourteen
