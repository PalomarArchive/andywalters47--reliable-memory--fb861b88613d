module

public import Gacs.Paper.Uniform.LiveCount

@[expose] public section

namespace Gacs.Paper.Uniform.Live
open Nine Twelve Template
open scoped Classical Template.Eval
noncomputable section
namespace RoundCast

open Access
def screen (x : Sample) := ports (looks (input x)) View.out

def LiteralGoal : Prop :=
  ∀ m : ℕ, (∀ r, Nonempty (Form m 104 (fun x => cast x.s (utility x.s.next) (screen x) r))) ∧
    Nonempty (Form m 104 (fun x => write x.s (utility x.s.next) (screen x)))

def VoteGoal : Prop :=
  ∀ a b c : ℕ, (∀ w, (a = w ∧ b = w ∨ a = w ∧ c = w ∨ b = w ∧ c = w) → vote a b c = w) ∧
    (∀ d, (a%4 = d ∧ b%4 = d ∨ a%4 = d ∧ c%4 = d ∨ b%4 = d ∧ c%4 = d) →
      vote a b c % 4 = d) ∧
    ((2 ≤ a%4 ∧ 2 ≤ b%4 ∨ 2 ≤ a%4 ∧ 2 ≤ c%4 ∨ 2 ≤ b%4 ∧ 2 ≤ c%4) →
      2 ≤ vote a b c % 4)

end RoundCast
end
end Gacs.Paper.Uniform.Live

