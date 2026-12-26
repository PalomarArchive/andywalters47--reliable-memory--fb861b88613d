module

public import Gacs.Paper.Frontier.BirthShape
public import Gacs.Paper.Uniform.LiveAttach

/-! §20.3. The actual program for a clean vacancy with one
issuing side must produce the exact printed letter, regardless
of the old active sender's other fields. The proof that a real
new colony reads as this letter is a separate obligation. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Newborn
open Eleven Twelve Thirteen Fourteen Gacs.Paper.Uniform
open Template Live Live.Access Live.Desk
open scoped Classical
noncomputable section

def Single (x : Sample) (j b : Bool) : Prop :=
  Table.clean x ∧ x.data.center = Upper.vacancy x.s (Upper.aux x.bottom x.slots) ∧
  x.data.side (!j) = x.data.center ∧
  (x.data.side j).2.1.kind.live ∧
  ((x.data.side j).2.1.req (!j)).on = true ∧
  (x.data.side j).2.1.core.val.color = b

def SealGoal : Prop :=
  ∀ {p : Plan} {m : ℕ} (v : Literal p m) (x : Sample) (j b : Bool),
    Single x j b → Table.output (machine v) x =
      (Control.Natal.print x.s b,fun _ => false)

end
end Gacs.Paper.Frontier.Newborn
