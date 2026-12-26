module

public import Gacs.Paper.S12.Timing

/-! 19.2, 19.7 and 19.8. The fixed pointwise instructions of the work tracks. A source selects a visible old port and one field. The instruction carries no packet values and cannot test a distant bit. -/

@[expose] public section

namespace Gacs.Paper.Twenty
open Twelve
open Strong (Word)
variable {s : Twelve.Level}

abbrev LaneSource (s : Level) := Option Bool × Fin (s.plan.h-1)

inductive LaneOp (s : Level) where
  | identity
  | fill (b : Bool)
  | copy (a : LaneSource s)
  | xor (a b : LaneSource s)
  | and (a b : LaneSource s)
  | vote (a b c : LaneSource s)

namespace LaneOp

/-- Every output bit uses only the corresponding bits of old inputs. -/
def run (op : LaneOp s) {w : ℕ} (old : Word w) (source : LaneSource s → Word w) : Word w :=
  match op with
  | .identity => old
  | .fill b => fun _ => b
  | .copy a => source a
  | .xor a b => fun i => source a i ^^ source b i
  | .and a b => fun i => source a i && source b i
  | .vote a b c => fun i =>
    (source a i && source b i) || (source a i && source c i) || (source b i && source c i)

/-- Restriction to a slice commutes with all work instructions,
including a fan-in-three vote. -/
theorem slice (op : LaneOp s) {w n : ℕ} (index : Fin n → Fin w)
    (old : Word w) (source : LaneSource s → Word w) :
    (op.run old source) ∘ index = op.run (old ∘ index) (fun a => source a ∘ index) := by
  cases op <;> rfl

end LaneOp
end Gacs.Paper.Twenty
