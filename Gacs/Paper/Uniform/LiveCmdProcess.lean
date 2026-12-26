module

public import Gacs.Paper.Uniform.LiveCmdTag

/-! §19.11. A member's actual selected job, with its
original address and elapsed local age. The upper bits other
than the order do not ride this broadcast. The encoded result
header travels separately on Hold. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave
open Nine Twelve Thirteen Seventeen Template Frontier Access
open scoped Classical Template.Eval
noncomputable section

variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x : ℤ} {root : Turn.seat s.next x = 0} {y : Triple s}


def updateMode (y : Triple s) :=
  updateBranch (task y).s (current (task y).blur).head

def targetOrder (v : Literal p m) (y : Triple s) :=
  let B := simulated s.next (utility s.next.next)
  expected B (Instruction.word B (intended v y)) (p.call (task y).blur).effect.orders

def workJob (v : Literal p m) (y : Triple s) (i : ℤ) (u : ℕ) :=
  let r : Visit := ⟨s.next,i,p.setup⟩
  if u < r.refreshCost then r.repair (updateMode y) u
  else r.after (targetOrder v y) (u-r.refreshCost)

private theorem atJob (b : Funded v (task y)) (a : Kept (task y))
    (i : ℤ) (u : ℕ) (f : Face) (live : f.member = true) (regular : f.germ = false)
    (age : f.age = s.next.process + u) (hi : f.age < s.next.growing) :
    (Visit.mk s.next i p.setup).issue (utility s.next.next) f (intended v y) =
      workJob v y i u := by
  let r := Visit.mk s.next i p.setup
  have mk : intended v y % 4 = 2 + (updateMode y).toNat := modeCode b a
  have r₀ : ¬(intended v y % 4 == 1) = true := by rw [beq_iff_eq]; omega
  have r₁ : (intended v y % 4 == 3) = updateMode y := by
    rw [mk]; cases updateMode y <;> rfl
  have h : s.next.process ≤ f.age ∧ f.age < s.next.growing := by omega
  change r.issue _ f _ = _
  rw [Visit.issue,ite_eq_left h,Visit.proc]
  simp only [regular,Bool.false_and,Bool.false_eq_true,live,Bool.not_true,
    ↓reduceIte,ite_eq_right r₀,r₁,show f.age-r.s.process = u from age ▸ Nat.add_sub_cancel_left _ _]
  rw [opcode b a]
  rfl

namespace Colonies
variable (h : Colonies v d) (reads : TwoReads v d root y) {i : ℤ}
    (a : inside s.next i) {t : ℕ}
    (lo : entry s.next i ≤ t) (hi : t < date s.next i s.next.growing)
include h reads a lo hi

theorem job :
    Access.job p (d.site v x t i).blur =
    workJob v y i (count s.next i t-s.next.process) := by
  have s₀ := stages s.next
  have s₁ := sides s.next i a
  have s₂ : s.next.Q ≤ s.next.compute := Fabric.available _
  have time : t < 132*(s.next.U+s.next.process) := by unfold date at hi; omega
  have endTime : t ≤ date s.next i s.next.U := by unfold date at hi ⊢; omega
  have clk := (h.sound _ time (by rw [entry_date] at lo;unfold date at lo;omega)).clock
  have period : s.next.process ≤ count s.next i t ∧ count s.next i t < s.next.growing := by
    rw [entry_date] at lo
    unfold date at lo hi
    unfold count
    omega
  let z := (d.site v x t i).blur
  let f := (current z).head
  have addr : f.addr = i := (Seed.located clk root a).1
  have age : f.age = count s.next i t := (Seed.located clk root a).2.trans
      (Nat.mod_eq_of_lt (by omega))
  have pair : f.member = true ∧ f.germ = false := by
    change decide ((d.site v x t i).data.center.2.1.kind = .member) = true ∧
      decide ((d.site v x t i).data.center.2.1.kind = .germ) = false
    rw [Seed.member clk]; decide
  change (Visit.mk s.next f.addr p.setup).issue (utility s.next.next) f
    (d.ballot v x t i).order = _
  rw [addr,h.retained reads a lo endTime]
  exact atJob reads.cost reads.kept i _ f pair.1 pair.2 (by omega) (by omega)

theorem pending :
    (p.call (d.site v x t i).blur).effect.pending =
      (workJob v y i (count s.next i t-s.next.process)).pending :=
  congrArg Task.pending (h.job reads a lo hi)

end Colonies

end
end Gacs.Paper.Uniform.Live.Desk.Wave

