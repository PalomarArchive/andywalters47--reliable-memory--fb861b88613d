module

public import Gacs.Paper.Uniform.LiveRecoverColumnGuard

/-! §§13.3,19.1. Repeat safety for the entire five-trial arithmetic tape, including the initial two-band read. These gates fit in the installed scalar prefix independently of the input bits. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Tree
open Gacs.Strong (Word)
open Twelve RS Parity
variable {d n t k m i j : ℕ}
set_option synthInstance.maxSize 1024

open Parity.Pulse
variable {w z : ℕ} {a : Register} {u : Expr}

theorem assignGuard (h : u.height ≤ 16) :
    ∀ z, Pulse.safe (n*w) (applyTo w a u z) :=
  Pulse.combine (allGuard n h) (Pulse.transfer (by unfold own;omega) a.owned
    (by have := a.small;omega))

theorem sendGuard (e : result ≠ a.val) :
    ∀ z, Pulse.safe (n*w) (distribute n w a z) := by
  apply Pulse.combine (fun _ => Pulse.scan pending.owned (by decide) _ _)
  apply Pulse.combine (Pulse.transfer (by unfold own result;omega) pending.owned (by decide))
  exact Pulse.combine (fun _ => Pulse.route pending.owned (by decide) _)
    (Pulse.transfer (by unfold own result;omega) a.owned e)

namespace Tape
def Clean : Tape → Prop
  | .empty => True
  | .collect a => result ≠ a.val
  | .localOp _ u => u.height ≤ 16
  | .join p q => Clean p ∧ Clean q

theorem Clean.secure {p : Tape} (h : Clean p) (n w : ℕ) :
    ∀ z, Pulse.safe (n*w) (emit n w p z) := by
  induction p with
  | empty => exact fun _ => Pulse.idle
  | collect a => exact sendGuard h
  | localOp a u => exact assignGuard h
  | join p q l r => exact Pulse.combine (l h.1) (r h.2)

theorem checkedMeasure (h : k ≤ 8) : Clean (measure k) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    have f := (factorBill received (by omega : k < 8)).2
    exact ⟨ih (by omega),f.trans (by decide),by change 95 ≠ 99+k%8;omega⟩

theorem checkedResidual (h : k ≤ 8) : Clean (challenge k) := by
  induction k with
  | zero => exact (by decide : (1:ℕ) ≤ 16)
  | succ k ih =>
    have f := (factorBill proposed (by omega : k < 8)).2
    exact ⟨ih (by omega),⟨f.trans (by decide),(by decide : 95 ≠ (91:ℕ))⟩,
      inspectBill.2.trans (by decide)⟩

theorem checkedTrials {r : List ℕ} (h : ∀ j ∈ r, j ≤ 4) : Clean (compete r) := by
  induction r with
  | nil => exact (by decide : (1:ℕ) ≤ 16)
  | cons j r ih =>
    exact ⟨ih (fun i e => h i (List.mem_cons_of_mem _ e)),
      (guessBill (h _ List.mem_cons_self)).2.trans (by decide),checkedResidual le_rfl,
      pickBill.2.trans (by decide)⟩

theorem solverGuard : Clean solver :=
  ⟨checkedMeasure le_rfl,checkedTrials (fun i h => by have := List.mem_range.mp h;omega),
    (by decide : (1:ℕ) ≤ 16)⟩

end Tape

theorem rawGuard {l : ℕ} (source : l < 30) :
    ∀ z, Pulse.safe ((n+2*4)*w) (rawJob w n l z) := by
  apply Pulse.combine _ (Tape.solverGuard.secure _ _)
  intro z i e
  have f : band w n l i < 60 := by
    unfold band Live.low Live.high Slot.box;dsimp;split <;> omega
  exact Pulse.copy (src:=band w n l i) e rfl received.owned (Or.inl f)
    (by change _ ≠ 97;omega)

end Gacs.Paper.Uniform.Live.Recover.Tree

