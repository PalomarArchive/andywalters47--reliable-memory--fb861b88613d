module

public import Gacs.Paper.Uniform.LiveLane23
public import Gacs.Paper.Frontier.RainGoal

/-! Each protected pass has 165 Q spare ages. Two neighbouring
passes cannot be interrupted by a single short delay at a fixed
pitch. Bounds here are on ages, not a physical observation claim. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Rain
open Eleven Twelve Thirteen Template Parity Frontier
open scoped Classical
noncomputable section
set_option maxRecDepth 3800
set_option maxHeartbeats 1600000
open Access

theorem cost : CostGoal := by
  refine ⟨?_,?_,?_,?_⟩
  · intro s big
    have paid := (Gap15.affordable (s:=s) big).fit
    have bound : s.U = s.growing + 13*s.Q := by unfold Level.U Level.stop; omega
    unfold Gap15.expandAges Gap15.shrinkAges at paid
    unfold turn verdict width base
    refine ⟨by omega,by omega,by omega,?_,?_⟩
    · intro i j h
      have p := Nat.mul_le_mul_right (512*s.Q) (show i.val+1 ≤ j.val from h)
      rw [Nat.succ_mul] at p
      omega
    intro i
    have p := Nat.mul_le_mul_right (512*s.Q) (show i.val+1 ≤ 3 from i.isLt)
    rw [Nat.succ_mul] at p
    omega
  · intro v aux x w off
    simp only [Visit.proc,Visit.previousProc,mark,off,Bool.false_eq_true,ite_false]
  · intro v aux x w m f
    simp only [Visit.proc,Visit.previousProc,f,m,Bool.false_and,Bool.not_true,Bool.false_eq_true,ite_false]
  intro v aux x w off on
  simp only [Visit.proc,off,Bool.not_false,ite_true,mark,on,ite_self]

theorem issue : IssueGoal := by
  constructor
  · intro s _ i k lt v eq a date
    subst s
    have h : k < width v.s := by unfold width;omega
    have ok : i.val * width v.s + k < 3*width v.s := by
      have q := Nat.mul_le_mul_right (width v.s) (show i.val+1 ≤ 3 from i.isLt)
      rw [Nat.succ_mul] at q
      omega
    have tm : (a-base v.s)/5 = i.val * width v.s + k := by
      unfold clock turn at date
      omega
    rw [work,tm]
    rw [ite_eq_left ok,Nat.mul_comm i.val,Nat.mul_add_div (by omega : 0 < width v.s),
      Nat.div_eq_of_lt h,Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt h]
  intro v k past
  unfold verdict clock at past
  exact ite_eq_right (by omega : ¬ (k - base v.s)/5 < 3*width v.s)

theorem vote : CastGoal := by
  intro s x d
  have old : Systematic.quiet (Gacs.Paper.Uniform.Live.Deck23.lanesOf s (ports x View.card) {}) (Slot.box Slot.util d) :=
    Prod.mk.inj (Gacs.Paper.Uniform.Live.Deck23.spared s (ports x View.card) Slot.util d (by decide))
  have mv := old.1
  have live : Live.Ribbon.stored (Slot.box Slot.util d) = true := by cases d <;> decide
  have shared : sharedSlot (Slot.box Slot.util d) = true := by cases d <;> decide
  cases d <;> simp [Slot.util,Slot.box] at mv live shared <;>
    simp [cast,counted,poll,Live.assign,Orders.majority,Orders.act,
      weave,Live.visible,Live.merge,mirror,mv,live,shared,Slot.box,Slot.util,Slot.hold,Slot.vote,
      actBit,atSide,screen,absent] <;> rfl

/-- The second destination reads the very same three old local vote banks. -/
theorem voteHold (s : Level) (x : Ten.Input View) (d : Bool) :
    cast s x (Slot.box Slot.hold d) = counted x d := by
  have old : Systematic.quiet (Gacs.Paper.Uniform.Live.Deck23.lanesOf s (ports x View.card) {}) (Slot.box Slot.hold d) :=
    Prod.mk.inj (Gacs.Paper.Uniform.Live.Deck23.spared s (ports x View.card) Slot.hold d (by decide))
  have mv := old.1
  have live : Live.Ribbon.stored (Slot.box Slot.hold d) = true := by cases d <;> decide
  have shared : sharedSlot (Slot.box Slot.hold d) = true := by cases d <;> decide
  cases d <;> simp [Slot.hold,Slot.box] at mv live shared <;>
    simp [cast,counted,poll,Live.assign,Orders.majority,Orders.act,
      weave,Live.visible,Live.merge,mirror,mv,live,shared,Slot.box,Slot.util,Slot.hold,Slot.vote,
      actBit,atSide,screen,absent] <;> rfl

end
end Gacs.Paper.Uniform.Live.Rain

