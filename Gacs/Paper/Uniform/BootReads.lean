module

public import Gacs.Paper.Uniform.BootFields
public import Gacs.Paper.Uniform.FixedWrite

/-! I → 19.5. The physical reply to an address query is read
from the previous write on the same center. Both sides, both
adjacency flags and Rand may change arbitrarily between reads. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template.Boot
open Nine Twelve Frontier
open scoped Classical
noncomputable section

variable (v : Writer) (x : Sample)
structure Ports where
  rand : Bool
  sides : Bool → Upper.Raw x.bottom x.slots
  adjacent : Bool → Bool

def observe (g : Ports x) : Sample :=
  ⟨x.bottom,x.slots,⟨(g.rand,Table.output v x),g.sides,g.adjacent⟩⟩

def stated := asNat (bits x.triple.2.1 (mark x 1) (mark x 0))
def prefixed := asNat (bits x.triple.2.1 (mark x 2) (mark x 1))
def value := asNat (bits x.triple.2.1 (mark x 0) x.trailer)

def statedCode : Num 1 stated := fetch .center countEnd top
def prefixedCode : Num 1 prefixed := fetch .center prefixEnd countEnd
def valueCode : Num 1 value := fetch .center top atUtility

variable (g : Ports x) (h : Table.clean x)
include h

theorem saved (i j : ℕ) (t : j ≤ x.slots.utility) :
    bits (observe v x g).triple.2.1 (Binary.width x.s+i) (Binary.width x.s+j) =
      bits (out (v.rows calls) x) (Binary.width x.s+i) (Binary.width x.s+j) := by
  let b := x.slots.bus x.bottom
  apply (extract b (observe v x g).triple.2.1 i j t).trans
  apply Eq.trans _ (extract b (out (v.rows calls) x) i j t).symm
  let d := Table.output v x
  exact congrArg (fun a => bits a i j) ((from_load b (Binary.code d.1) d.2 g.rand g.adjacent).trans
    (Table.executed v x h).2)

variable (room : fits x) (l : live x)
include room l

theorem written_address :
    cursor (observe v x g) = ordinal x % 2^width x := by
  have e := (saved v x g h (cutoff x 3) (cutoff x 2) (Nat.sub_le _ _)).trans
    (index (v.rows calls) x room l)
  exact (congrArg asNat e).trans (binary_value _ _)

theorem written_number :
    stated (observe v x g) = length (v.rows calls) % 2^width x := by
  have e := (saved v x g h (cutoff x 1) (cutoff x 0) (Nat.sub_le _ _)).trans
    (amount (v.rows calls) x room l)
  exact (congrArg asNat e).trans (binary_value _ _)

theorem written_prefix :
    prefixed (observe v x g) = p (length (v.rows calls)) % 2^width x := by
  have e := (saved v x g h (cutoff x 2) (cutoff x 1) (Nat.sub_le _ _)).trans
    (header (v.rows calls) x room l)
  exact (congrArg asNat e).trans (binary_value _ _)

theorem written_reply :
    value (observe v x g) = (reply (v.rows calls) x).toNat := by
  have e := (saved v x g h (cutoff x 0) x.slots.utility le_rfl).trans
    (bit (v.rows calls) x room l)
  apply (congrArg asNat e).trans
  cases reply (v.rows calls) x <;> decide

end
end Gacs.Paper.Uniform.Template.Boot
