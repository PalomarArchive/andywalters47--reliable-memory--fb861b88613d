module

public import Finish.RowOn
public import Gacs.Paper.S17.Relight.GuardLocal

/-! §17.2. Classify the actual states that can still prevent recovery inside a strike. Six local witnesses cover all failures. Witnesses can coexist. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

namespace RecoveryWindow
variable {e : j.RecoveryWindow}



/-- A pitch and its right neighbour are in the local test exactly
when at least one of them is under a damaged test window. -/
def atScar (e : j.RecoveryWindow) (k : ℕ) :=
  k+1 < j.s.Q ∧ (e.scar k ∨ e.scar (k+1))

/-- A vacancy or latency, a live competing kind, a displaced member,
a hue conflict, a clock mismatch, or a period crossing at a damaged
end of the colony. No global failed-recovery premise in the labels. -/
inductive Obstruction (e : j.RecoveryWindow) (t : Time) : Prop
  | empty (k : ℕ) (on : k < j.s.Q) (hit : e.scar k)
      (cold : ¬(stateRow j.r j.h e.y t k).kind.live)
  | foreign (k : ℕ) (on : k < j.s.Q) (hit : e.scar k)
      (live : (stateRow j.r j.h e.y t k).kind.live)
      (other : (stateRow j.r j.h e.y t k).kind ≠ .member)
  | displaced (k : ℕ) (on : k < j.s.Q) (hit : e.scar k)
      (mem : (stateRow j.r j.h e.y t k).kind = .member)
      (wrong : (stateRow j.r j.h e.y t k).addr.val ≠ (k:ℤ))
  | hue (k : ℕ) (hit : e.atScar k)
      (left : (stateRow j.r j.h e.y t k).kind = .member)
      (right : (stateRow j.r j.h e.y t (k+1)).kind = .member)
      (different : (stateRow j.r j.h e.y t k).color ≠ (stateRow j.r j.h e.y t (k+1)).color)
  | skew (k : ℕ) (hit : e.atScar k)
      (left : (stateRow j.r j.h e.y t k).kind = .member)
      (right : (stateRow j.r j.h e.y t (k+1)).kind = .member)
      (different : ¬consistentTime (stateRow j.r j.h e.y t k) (stateRow j.r j.h e.y t (k+1)))
  | boundary (k : ℕ) (on : k < j.s.Q) (hit : e.scar k)
      (tip : k=0 ∨ k+1=j.s.Q)
      (old : j.s.U-1 ≤ (stateRow j.r j.h e.y t k).age.on+j.s.Q)
      (full : cohort j.r j.h e.y t)
      (atLink : ∃ n, n+1 < j.s.Q ∧ ¬commonOn (stateRow j.r j.h e.y t n)
        (stateRow j.r j.h e.y t (n+1)))

theorem join_regular {s : Level} {x y : Cell s}
    (l : regularMember x) (r : regularMember y)
    (positions : y.addr.val = x.addr.val+1) (color : x.color = y.color)
    (clock : consistentTime x y) : siblings x y true := by
  have nx : x.kind ≠ .germ := by rw [l.1]; decide
  have ny : y.kind ≠ .germ := by rw [r.1]; decide
  refine ⟨by rw [l.1];trivial,by rw [r.1];trivial,?_,color,fun h => (nx h).elim⟩
  rcases clock with same|cut
  · left
    refine ⟨same,positions,iff_of_false nx ny,?_,?_⟩
    · simp [growthLink,l.1,r.1]
    · simp [growthLink,l.1,r.1]
  right
  refine ⟨?_,cut,fun h => nx h.1,fun h => ny h.1⟩
  unfold index
  rw [Int.emod_eq_of_lt r.2.1 r.2.2,Int.emod_eq_of_lt l.2.1 l.2.2]
  exact positions
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
