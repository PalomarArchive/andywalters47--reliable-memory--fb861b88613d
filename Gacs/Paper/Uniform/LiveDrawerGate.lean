module

public import Gacs.Paper.Uniform.LiveDrawerClear

/-! §19.11. The emitted gate is determined by the requested
operation. All required operands occupy the three input lanes.
Unused lanes can hold arbitrary old values. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.Drawer
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Repair Recover ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z : ℕ}


open Strong (Word)

inductive Evaluates {w : ℕ} (bank : ℕ → Word w) : Act → Word w → Prop where
  | fill (b : Bool) : Evaluates bank (.fill b) (fun _ => b)
  | take : Evaluates bank (.copy (none,loadSlot 0)) (bank 0)
  | parity : Evaluates bank (.xor (none,loadSlot 0) (none,loadSlot 1))
      (fun i => bank 0 i ^^ bank 1 i)
  | both : Evaluates bank (.and (none,loadSlot 0) (none,loadSlot 1))
      (fun i => bank 0 i && bank 1 i)
  | vote : Evaluates bank (.vote (none,loadSlot 0) (none,loadSlot 1) (none,loadSlot 2))
      (fun i => Live.majority (bank 0 i) (bank 1 i) (bank 2 i))

theorem Evaluates.project {w ℓ : ℕ} {bank : ℕ → Word w} {op : Act} {v : Word w}
    (e : Evaluates bank op v) (index : Fin ℓ → Fin w) :
    Evaluates (fun i => bank i ∘ index) op (v ∘ index) := by
  cases e <;> constructor

variable {w ℓ : ℕ} {u : Ten.Input (Packets s w)} {src : Operand → Word w}
    {bank : ℕ → Word w}

def Collected (data : Operand → Word w) (bank : ℕ → Word w) (c : Circuit) :=
  ∀ k < 3, ∀ pair, c.args k = some pair → bank k = data pair

theorem gate (j : Box s) (op : LaneOp s)
    (old : ∀ a, src (operand a) = Command.source u a)
    (ready : Collected src bank (fromGate j op)) :
    Evaluates bank (fromGate j op).gate (op.run (u.center (mailAt j)) (Command.source u)) := by
  have val (k : ℕ) (b : k < 3) (a : LaneSource s)
      (g : (fromGate j op).args k = some (operand a)) :=
    (ready _ b _ g).trans (old a)
  cases op with
  | identity =>
    have v := val 0 (by decide) (none,j) rfl
    change bank 0 = u.center (mailAt j) at v
    rw [LaneOp.run,← v];exact .take
  | fill b => exact .fill b
  | copy a =>
    rw [LaneOp.run,← val 0 (by decide) a rfl];exact .take
  | xor a b =>
    rw [LaneOp.run,← val 0 (by decide) a rfl,← val 1 (by decide) b rfl];exact .parity
  | and a b =>
    rw [LaneOp.run,← val 0 (by decide) a rfl,← val 1 (by decide) b rfl];exact .both
  | vote a b c =>
    rw [LaneOp.run,← val 0 (by decide) a rfl,← val 1 (by decide) b rfl,
      ← val 2 (by decide) c rfl];exact .vote

theorem issue (j : Box s) (c : Command s ℓ w)
    (old : ∀ a, src (operand a) = Command.source u a)
    (post : ∀ q, c.offer j = some q → src (postSlot,0) = u.center (payloadAt q))
    (ready : Collected src bank (circuit c j)) :
    Evaluates bank (circuit c j).gate (c.sent u j) := by
  unfold circuit at ready ⊢
  unfold Command.sent
  cases e : c.offer j with
  | some q =>
    rw [e] at ready
    change Evaluates bank _ (u.center (payloadAt q))
    rw [← post q e,← ready 0 (by decide) (postSlot,0) rfl]
    exact .take
  | none =>
    rw [e] at ready
    simp only [Option.isSome_none,Bool.false_eq_true,ite_false] at ready ⊢
    cases f : c.peer j with
    | some pair =>
      rcases pair with ⟨k,a⟩
      rw [f] at ready
      have eq := (ready 0 (by decide) (operand (some k,a)) rfl).trans (old (some k,a))
      change Evaluates bank _ (u.side k (mailAt a))
      change bank 0 = u.side k (mailAt a) at eq
      rw [← eq]
      exact .take
    | none =>
      rw [f] at ready
      exact gate j (c.localOp j) old ready


end
end Gacs.Paper.Uniform.Live.Systematic.Drawer
