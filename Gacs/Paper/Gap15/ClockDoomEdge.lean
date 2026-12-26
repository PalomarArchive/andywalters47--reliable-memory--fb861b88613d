module

public import Gacs.Paper.Gap15.ClockArrival
public import Gacs.Paper.S17.LastAnimation

/-! G · §16.4 → §20.2. After the whole row has decided to retire, no noncentral clock can rephase around the terminal age, or retreat below the permission cutoff, while its matched neighbors are still in the old band. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}

open Fifteen Gap15
namespace Doom


def late (x : Cell s) := s.U-2*s.Q < x.age.val

theorem ordinary {x y : Cell s} (old : late x) (other : late y) :
    offset x.age y.age = (y.age.val:ℤ)-x.age.val := by
  have : 4*s.Q ≤ s.U := le_add_self
  have a := x.age.isLt
  have b := y.age.isLt
  unfold late at old other
  exact direct_offset x.age y.age (by omega) (by omega)

theorem jump_both {u : Ten.Input (Marked s)} {d : Bool → Depth}
    (move : moves u d) (r : Bool) :
    u.adjacent r ∧ Matched u.center.toCell (u.side r).toCell r ∧
      0 < Seventeen.jump u.center.raise u.center.toCell (u.side r).toCell := by
  obtain ⟨j,_,_,_,links,_,back,next,_⟩ := move
  refine ⟨(links r).1,(links r).2,?_⟩
  rcases show r = j ∨ r = !j by cases r <;> cases j <;> decide with rfl|rfl
  · exact next
  exact lt_of_lt_of_eq (by decide : (0:ℤ) < 1) back.symm

theorem inward {u : Ten.Input (Marked s)} {d : Bool → Depth}
    (move : moves u d) (old : late u.center.toCell)
    (neighbors : ∀ r, u.adjacent r → Matched u.center.toCell (u.side r).toCell r →
      late (u.side r).toCell)
    (off : u.center.addr.val ≠ center s) (up : u.center.raise = true) :
    u.center.age.val+1 < s.U := by
  let r := decide (u.center.addr.val < center s)
  obtain ⟨adj,m,g⟩ := jump_both move r
  have near : centerDist (u.side r).toCell < centerDist u.center.toCell := by
    rw [centerDist,centerDist,m.next,sign]
    simp only [r,decide_eq_true_eq,abs_eq_max_neg]
    split <;> omega
  have limit := (u.side r).age.isLt
  rw [up,Seventeen.jump,ordinary old (neighbors r adj m),signed,ite_eq_left rfl] at g
  omega

theorem outward {u : Ten.Input (Marked s)} {d : Bool → Depth}
    (move : moves u d) (old : late u.center.toCell)
    (neighbors : ∀ r, u.adjacent r → Matched u.center.toCell (u.side r).toCell r →
      late (u.side r).toCell)
    (down : u.center.raise = false) :
    s.U-2*s.Q+1 < u.center.age.val := by
  let r := decide (center s ≤ u.center.addr.val)
  obtain ⟨adj,m,g⟩ := jump_both move r
  have far : centerDist u.center.toCell < centerDist (u.side r).toCell := by
    rw [centerDist,centerDist,m.next,sign]
    simp only [r,decide_eq_true_eq,abs_eq_max_neg]
    split <;> omega
  have l := neighbors r adj m
  rw [down,Seventeen.jump,ordinary old l,signed,ite_eq_right (by decide)] at g
  unfold late at l
  omega

end Doom


end Stage

end
end Gacs.Paper.Frontier
