module

public import Gacs.Paper.Uniform.LiveDrawerLimits

/-! §19.11. Each drawer has exactly three 20Q input transfers,
Q pointwise calls and one 20Q output transfer. All offsets are
physical addresses inside the assigned block. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.Drawer
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Repair Recover ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N k : ℕ}


variable {r n₀ n₁ n₂ n₃ : ℕ} {y : Wave.Triple s} {side : Option Bool}

def one (v : Literal p m) (y : Wave.Triple s) (j : Box s.next) : TableAt :=
  fun i => (visitAt p s i).doOne (targetOrder v y) j
def offset (s : Level) (k : ℕ) := k*(20*s.Q)
def atInput (s : Level) (n k : ℕ) := n+offset s k

abbrev Block (v : Literal p m) (y : Wave.Triple s) (n : ℕ) (j : Box s.next) :=
  SpanAt v y n (81*s.next.Q) (one v y j)

def lead (s : Level) (a : Option Operand) (k : ℕ) (t : ℕ) : Option Leg :=
  match a with
  | none => none
  | some (b,z) => transferOne s (low b) (loadSlot k) z 0 (Live.span s) t
def pulling (v : Literal p m) (y : Wave.Triple s) (j : Box s.next) (k : ℕ) :=
  lead s.next ((circuit (targetOrder v y) j).args k) k

theorem next (s : Level) (n k : ℕ) :
    atInput s n (k+1) = atInput s n k + 20*s.Q := by
  rw [atInput,atInput,offset,offset,Nat.succ_mul,Nat.add_assoc]

theorem before (s : Level) (e : k < 3) : offset s k + 20*s.Q ≤ 60*s.Q := by
  have l := Nat.mul_le_mul_right (20*s.Q) e
  rw [Nat.succ_mul] at l
  unfold offset;omega

theorem beginning (u : Visit) {n w : ℕ} (c : Command u.s n w) (j : Box u.s)
    (e : k < 3) (b : t < 20*u.s.Q) :
    u.doOne c j (offset u.s k+t) =
      Live.copy (lead u.s ((circuit c j).args k) k t) := by
  have a := before u.s e
  have div : (offset u.s k+t)/(20*u.s.Q)=k := by
    unfold offset
    rw [Nat.mul_comm,Nat.mul_add_div (by omega),Nat.div_eq_of_lt b,Nat.add_zero]
  have rem : (offset u.s k+t)%(20*u.s.Q)=t := by
    unfold offset
    rw [Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt b]
  simp only [Visit.doOne,ite_eq_left (show offset u.s k+t < 60*u.s.Q by omega),div,rem]
  cases (circuit c j).args k <;> rfl

variable {j : Box s.next} (run : Block v y n j)
include run

theorem firstLeg (e : k < 3) :
    Interval v y (atInput s.next n k) (20*s.next.Q) (pulling v y j k) := by
  apply run.legSegment
  · have := before s.next e;omega
  exact fun i t b => beginning (visitAt p s i) (targetOrder v y) j e b

theorem ending :
    Interval v y (n+61*s.next.Q) (20*s.next.Q)
      ((cross s.next Slot.updated resultSlot 0 (baseAt j) false).run s.next) := by
  apply run.legSegment _ _ (by omega)
  intro i t _
  simp only [one,visitAt,Visit.doOne,
    ite_eq_right (show ¬(61*s.next.Q+t < 60*s.next.Q) by omega),
    ite_eq_right (Nat.le_add_right (61*s.next.Q) t).not_gt,Nat.add_sub_cancel_left]
  rfl

theorem firing : Pulse v y (n+60*s.next.Q) (circuit (targetOrder v y) j).gate := by
  constructor
  intro l b
  rw [Nat.add_assoc]
  refine ⟨run.paid (by omega),?_⟩
  intro i
  rw [run.row _ (by omega) _ (subcolumn (Repair.fitsAt _).1 i)]
  have point : (visitAt p s (0+i.val : ℕ)).point 0 (Live.span s.next) = true := by
    apply decide_eq_true
    have bound : i.val < Live.span s.next := i.isLt
    dsimp only [visitAt]
    omega
  simp only [one,Visit.doOne,show (visitAt p s (0+i.val : ℕ)).s = s.next by rfl,
    ite_eq_right (Nat.le_add_right (60*s.next.Q) l).not_gt,
    ite_eq_left (show 60*s.next.Q+l < 61*s.next.Q by omega),point,ite_true]
  exact ⟨oneWrite _ _,rfl⟩


end
end Gacs.Paper.Uniform.Live.Systematic.Drawer
