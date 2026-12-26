module

public import Gacs.Paper.S17.LossRead

/-! §17.2 → first lost member. All active death callers are resolved on the actual control table before projecting the pertinent departure cases. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Control
open Ten (Input)
variable {s : Level} {i : Input (Control.S s)} {d : Control.D s}

/-- A surviving unmarked member cannot be retired by a
live contest or channel guard. The only expedited death is
Purge, or Die acting on a decaying exposed member. -/
theorem active_causes (m : i.center.2.kind = .member)
    (payment : Control.charged i) : purgeHere i ∨ marksKill i := by
  rcases payment with h|⟨j,h⟩|h|h|h|⟨⟨j,h⟩,_⟩|timeout
  · exact (h.1 m).elim
  · have z : i.center.2.kind = .germ := h.1.1
    exact Kind.noConfusion (m.symm.trans z)
  · exact .inl h
  · exact .inr h
  · exact (member_priority m h).elim
  · exact Kind.noConfusion (m.symm.trans h)
  exact (timeout.1.2.1 m).elim

/-- An actual member disappears only at its doomed Finish
or the charged last tick of an armed two-phase Die. Program
updates to the result field do not affect the distinction. -/
theorem departure (h : Follows i d) (m : i.center.2.kind = .member)
    (lost : d.kind ≠ .member) :
    (ending i ∧ (cells i).center.doomed = true) ∨
    (i.center.2.death.dying = true ∧ i.center.2.death.wait.val = 1 ∧
      (purgeHere i ∨ marksKill i)) := by
  have live : i.center.2.kind.live := by rw [m];trivial
  rw [h.kind,change,ite_eq_right live.1,ite_eq_right live.2,living] at lost
  cases g : timerOut i with
  | none =>
    rw [timerOut] at g
    split at g
    · rename_i paid
      rw [Fourteen.next] at g
      split at g
      · rename_i kill
        have p := Bool.and_eq_true _ _ |>.mp kill
        exact .inr ⟨p.1,(fires _).mp p.2,active_causes m paid⟩
      contradiction
    contradiction
  | some c =>
    rw [g] at lost
    dsimp only at lost
    by_cases f : ending i
    · rw [ite_eq_left f,finish] at lost
      split at lost
      · rename_i done
        exact .inl ⟨f,done.resolve_right (fun d => Kind.noConfusion (m.symm.trans d.1))⟩
      exact (lost rfl).elim
    rw [ite_eq_right f] at lost
    exact (lost m).elim

/-- At the charged loss the tested gate is either an
unbacked Purge site or an exposed site marked for decay. -/
theorem loss_branches (m : i.center.2.kind = .member)
    (p : purgeHere i ∨ marksKill i) :
    (∃ j, ¬supportsAt (cells i) j ∧ ¬endCell j (cells i).center.toHead ∧
      ((i.center.2.depth (!j)).val ≤ delta ∨
        ((cells i).center.doomed = true ∧ s.U-2*s.Q < (cells i).center.age.val))) ∨
      (i.center.2.decaying = true ∧ anyExposed (read i)) := by
  rcases p with ⟨j,z,k,h⟩|h
  · exact .inl ⟨j,z,fun g => purge_member i m k (.inl ⟨m,g⟩),
      h.imp_right (fun a => a.resolve_left (fun e => e m))⟩
  exact .inr ((member_marks m).mp h)

end
end Gacs.Paper.Seventeen
