module

public import Gacs.Paper.Uniform.BootInput
public import Gacs.Paper.Uniform.EvalJoint

/-! I → F, 19.5 Initialize. Instantiate the header writer
in the very same local machine as the vote and posts. On
the self-text part of the tape, the initializer's actual
output is the required symbol, from the local prefix reads.
The remaining addresses and physical scheduling are open. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template.Boot
open Nine Twelve Frontier
open scoped Classical Eval
noncomputable section

variable {α : Type} [Fintype α] [Nonempty α]
  (b : Eval.Adjunct α) (c : Suffix) (r : Higher)
abbrev Record (α : Type) := Eval.Track Uniform.device (Eval.Buffer α)
def prepared := Eval.program Uniform.device (feed (Record α) c) (Eval.localTracks Uniform.device b)
def agent := actual (prepared b c) r

theorem same : agent b c r =
    Eval.self b (feed (Record α) c) (spare (Record α) r) := rfl

private theorem enough (v : Writer) (z : Sample) (A : ℕ) :
    P v + N v < (Eval.price v z A).space := by
  have h := base_length (v.rules calls) (text (v.rules calls) z.F).length z.q
  change _ < lengthBound (v.rules calls) (text (v.rules calls) z.F).length z.q + 1
  have k : N v ≤ (text (v.rules calls) z.F).length := by unfold N; rw [text_length]; omega
  unfold P
  omega

theorem input (v : Writer) (z : Sample) (A : ℕ) :
    Eval.input v z A = front v ++ (Process.directory z.F ++ inputsOf z.triple) := by
  change Process.startText _ ++ ((Nine.rules.write _ ++ Process.directory z.F) ++ _) = _
  rw [front,List.append_assoc,List.append_assoc]

variable (z x : Sample) (A : ℕ)
theorem initialize_front
    (priceOK : Fabric.affordable A z.bottom z.slots.utility)
    (fund : Eleven.funded z.bottom.plan)
    (cost : Fabric.threshold ((agent b c r).rules calls) A z.bottom.plan.h ≤ z.bottom.plan.R)
    (same_level : x.s = z.bottom)
    (h : Eval.Proper Uniform.device (Eval.Buffer α) x)
    (on : Eval.reset x.blur)
    (history : Sequence (prepared b c) r x)
    (position : 1 ≤ ordinal x ∧ ordinal x ≤ P (agent b c r) + N (agent b c r)) :
    (Eval.projection Uniform.device (α := Eval.Buffer α)
      (Table.output (agent b c r) x)).1 =
    Nine.setup (bigger Uniform.device.work) (Nine.letters (Eval.input (agent b c r) z A))
      (Eval.price (agent b c r) z A).space (ordinal x) := by
  let v := agent b c r
  have size : 1+P v+N v < x.s.Q := by
    rw [same_level]
    exact room v z A (Fabric.paid _ _ _ _ priceOK fund cost).1
  apply Eval.start Uniform.device (feed (Record α) c) (Eval.localTracks Uniform.device b)
    (spare (Record α) r) x h on
  have j : ordinal x < (Eval.price v z A).space := position.2.trans_lt (enough v z A)
  have g : 0 < (ordinal x:ℤ) ∧ (ordinal x:ℤ) < (Eval.price v z A).space := by omega
  have l : ordinal x - 1 < (front v).length := by rw [front_size]; unfold v; omega
  change (feed (Record α) c).symbol x.blur =
    Eval.symbolAt (Nine.letters (Eval.input v z A)) (Eval.price v z A).space (ordinal x)
  rw [Eval.symbolAt,ite_eq_left g,supplied_letter history c size position,input,
    Nine.letters,List.getElem?_map,show ((ordinal x:ℤ)-1).toNat = ordinal x - 1 by omega,
    List.getElem?_append_left l]
  change (front v)[ordinal x-1]?.map binaryLetter = _
  rw [List.getElem?_eq_getElem l]
  rfl

end
end Gacs.Paper.Uniform.Template.Boot
