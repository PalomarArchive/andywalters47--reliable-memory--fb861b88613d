module

public import Gacs.Paper.Frontier.RecoverPending
public import Gacs.Paper.Uniform.LiveParityInputs

/-! §19.5. A complement decode may change data pins. It cannot change
either of the two adjacency pins used by the evaluator. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Loading
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity Live.Recover
open scoped Classical Template.Eval
noncomputable section
open Systematic

variable {v : Live.Visit} {i j t n b k r : ℕ} {s : Level} {u : Need} {c : Live.Clock}


def normalRequest (v : Live.Visit) (q : Live.Task) :=
  ∀ u, q.pending = some u → Receiver.pending u →
    u.level = v.s ∧ u.addr = v.addr ∧ u.output = whole u.output.slot

theorem everyCompute (v : Live.Visit) (c : Live.Clock) : normalRequest v (v.compute c) := by
  have l (a b : ℕ) : normalRequest v (v.legalize a b) := by
    rw [Visit.legalize]
    split
    · intro u h; cases h
    split
    · intro u h; cases h
    split <;> intro u h _ <;> cases h <;> exact ⟨rfl,rfl,rfl⟩
  have p (r t : ℕ) : normalRequest v (v.prepare r t) := by
    simp only [Visit.prepare,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
    split
    · exact l _ _
    generalize t - (if r = 0 then 6*v.legalPeriod else 0) = n
    generalize n / v.code = idx
    split
    · intro u h _; cases h;exact ⟨rfl,rfl,rfl⟩
    split
    · intro u h; cases h
    split
    · intro u h _; cases h;exact ⟨rfl,rfl,rfl⟩
    intro u h q;cases h
    have m := q.1
    change (Scope.adjacent (decide (3 ≤ idx))).number = 0 at m
    simp [Scope.number] at m
  have q (t : ℕ) : normalRequest v (v.flags t) := by
    unfold Visit.flags
    dsimp only
    split
    · intro u h;cases h
    split
    · intro u h;cases h
    generalize decide (4 ≤ t/(v.gap+v.code)) = side
    split <;> intro u h q <;> cases h <;> have m := q.1 <;> cases side <;> cases m
  rw [Visit.compute]
  split
  · intro u h;cases h
  split
  · split
    · exact q _
    intro u h;cases h
  split
  · exact p _ _
  split
  · intro u h _;cases h;exact ⟨rfl,rfl,rfl⟩
  split
  · intro u h _;cases h;exact ⟨rfl,rfl,rfl⟩
  intro u h;cases h

end
end Gacs.Paper.Frontier.WorkBand.Loading
