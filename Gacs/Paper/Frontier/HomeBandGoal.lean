module

public import Gacs.Paper.Frontier.CradleGoal
public import Gacs.Paper.Frontier.LiftStripe
public import Gacs.Paper.Uniform.LiveReaderLiteral

/-! §§14.8, 19.12 and 19.13. Isolated candidate on the nonmember
branch of Proc. The same operation that initializes germs also
writes growth cells. Its position is their future local address.
Only this candidate occupies a late slot. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.HomeBand
open Eleven Twelve Thirteen Template Parity Frontier
open scoped Classical
noncomputable section
set_option maxRecDepth 3800
set_option maxHeartbeats 1600000
open Access

def addressGoal : Prop :=
  (∀ (s : Level) (i : Address s), (position s i.val:ℤ) = i.val % (s.Q:ℤ)) ∧
  (∀ (s : Level) (i : ℤ), innerAddr s i → position s i = i.toNat)

/-- Term sizes used unchanged in the installed literal. -/
def WiringGoal : Prop :=
  (∀ m (p : Access.Plan), Nonempty (Schedule m 142 (fun t =>
    Visit.proc (visit p t) (utility t.s.next) (current t).head (current t).old.votes.order))) ∧
  ∀ m (D : Sample → Need), Demand m 144 D →
    Nonempty (Wiring m 198 (fun t => write (D t)))

end
end Gacs.Paper.Uniform.Live.HomeBand
