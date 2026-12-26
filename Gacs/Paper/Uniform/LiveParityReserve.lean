module

public import Gacs.Paper.Uniform.LiveParityIngress
public import Gacs.Paper.Uniform.LiveParityScheduled

/-! §19.5 → the two argument reads. A fixed arithmetic
calendar for the 18 apertures that re-encode an input during
the first computation. They finish before all five argument
loads and before any local call enters Process. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section


open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open scoped Classical Template.Eval
namespace Warp
open Systematic
variable {v : Visit} {i j t n b k : ℕ}

abbrev Index := Fin 6 × Fin 3

def first (v : Visit) (h : Index) :=
  v.s.compute + Eval.unit v.s + h.1.val*v.legalPeriod +
    h.2.val*Systematic.span v + v.gap + v.code

def last (v : Visit) (h : Index) := first v h+v.code
def ready (v : Visit) := v.s.compute + (Eval.unit v.s + 6*v.legalPeriod)

def has (v : Visit) (h : Index) (a : ℕ) := first v h ≤ a ∧ a < last v h

theorem range (v : Visit) (h : Index) :
    v.s.compute ≤ first v h ∧ first v h < last v h ∧ last v h ≤ ready v := by
  have p := Nat.mul_le_mul_right v.legalPeriod h.1.isLt
  have r := Nat.mul_le_mul_right (Systematic.span v) h.2.isLt
  rw [Nat.succ_mul] at r p
  have e : v.legalPeriod = 3*Systematic.span v + v.s.Q := rfl
  have q := (costs v).2.1
  unfold last first ready
  unfold Systematic.span at *
  omega

theorem space (paid : calendarFee v.setup ≤ v.s.plan.R) :
    ready v + 2*v.s.Q < v.s.process := by
  have x : 6*v.legalPeriod+5*v.code+6*v.s.Q ≤ Eval.unit v.s := (v.phase paid).1
  have z : 4*Eval.unit v.s ≤ Eval.span v.s := by unfold Eval.unit;omega
  have p : 3*Eval.span v.s ≤ v.s.compute := by unfold Eval.span;omega
  have q : v.s.process = v.s.compute+v.s.compute := rfl
  have a := (stages v.s).1
  unfold ready
  omega

theorem disjoint (g h : Index) (l : first v g < last v h)
    (r : first v h < last v g) : g = h := by
  have a : ∀ (x : Index), last v x ≤ v.s.compute + Eval.unit v.s +
      (x.1.val+1)*v.legalPeriod := by
    intro x
    have u := Nat.mul_le_mul_right (Systematic.span v) x.2.isLt
    rw [Nat.succ_mul] at u
    have e : v.legalPeriod = 3*Systematic.span v + v.s.Q := rfl
    rw [last,first,Nat.succ_mul]
    unfold Systematic.span at *
    omega
  have b (x y : Index) (t : first v x < last v y) : x.1.val ≤ y.1.val := by
    by_contra! z
    have m := Nat.mul_le_mul_right v.legalPeriod z
    have := a y
    rw [Nat.succ_mul] at m this
    unfold first at t
    omega
  have eq := le_antisymm (b g h l) (b h g r)
  have c (x y : Index) (m : x.1.val = y.1.val) (t : first v x < last v y) :
      x.2.val ≤ y.2.val := by
    by_contra! z
    have u := Nat.mul_le_mul_right (Systematic.span v) z
    rw [Nat.succ_mul] at u
    rw [last,first,first,m] at t
    unfold Systematic.span at *
    omega
  exact Prod.ext (Fin.ext eq) (Fin.ext (le_antisymm (c _ _ eq l) (c _ _ eq.symm r)))


end Warp

end
end Gacs.Paper.Uniform.Live.Parity

