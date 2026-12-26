module

public import Gacs.Paper.Control.Request
public import Gacs.Paper.Control.Fields
public import Gacs.Paper.Frontier.Signal

/-! §14.8. One call of the outer end of a row. In the growth window, with the growth flag on and a partner behind it, the end
member writes a growth wish to the outside. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Gap15 Control
open scoped Classical
noncomputable section

variable {s : Level} {w : Ten.Input (Control.S s)} {k : Bool}

theorem far_end (s : Level) (k : Bool) : endAddr s k ≠ endAddr s (!k) := by
  have q := (stages s).1
  cases k <;> simp [endAddr] <;> omega

theorem index_end {x : Head s} (h : x.addr.val = endAddr s k) : index x = endAddr s k := by
  have q := (stages s).1
  unfold index
  rw [h]
  cases k <;> simp only [endAddr,Bool.false_eq_true,ite_false,ite_true]
  · simp
  · exact Int.emod_eq_of_lt (by omega) (by omega)

/-- The support test of an outer end needs only its inner partner. -/
theorem end_supported (at' : (front w).center.addr.val = endAddr s k) (bond : paired (basis (front w)) (!k)) :
    armSupport (front w) k := by
  refine .inl ⟨bond,fun h => ?_⟩
  have e : index (front w).center.toHead = endAddr s k := index_end at'
  exact far_end s k (e.symm.trans h)

theorem end_grows (mem : (front w).center.kind = .member) (at' : (front w).center.addr.val = endAddr s k)
    (bond : paired (basis (front w)) (!k)) (lo : growAt s < (front w).center.age.val)
    (hi : (front w).center.age.val ≤ stopAt s) (flag : (front w).center.growing k = true) : growingTo w k :=
  ⟨lo,hi,flag,end_supported at' bond,.inr ⟨at',mem⟩,fun h => Bool.noConfusion h⟩

/-- **The wish of the end cell.** At its own end a member does not announce and it is no germ, so the growth offer is the wish. -/
theorem end_wish (mem : (front w).center.kind = .member) (at' : (front w).center.addr.val = endAddr s k)
    (bond : paired (basis (front w)) (!k)) (lo : growAt s < (front w).center.age.val)
    (hi : (front w).center.age.val ≤ stopAt s) (flag : (front w).center.growing k = true) : wishStep w k = .growth k := by
  have grows := end_grows mem at' bond lo hi flag
  have silent : ¬announces w k := by
    rintro ⟨want,_⟩
    have own : legitimate (cells w).center k := by
      refine .inl ⟨mem,?_⟩
      exact index_end (x := (front w).center.toHead) at'
    exact want.1.2.2 own
  have plain : ¬germWants w.center.2.sprout k := fun g => by
    have : w.center.2.sprout.kind = .member := mem
    rw [g.1] at this
    cases this
  rw [wishStep,ite_eq_right silent,ite_eq_right plain,ite_eq_left grows]

end
end Gacs.Paper.SteadyBirth
