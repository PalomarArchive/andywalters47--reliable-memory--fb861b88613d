module

public import Gacs.Paper.Frontier.CradleFork
public import Gacs.Paper.S17.TicketApart

/-! §§13.3 and 14.8. Bound the old writer clock by its real stored March counter, never by assumed synchrony. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Splice
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {s : Level} {S D : Type} {A : Scene s S D}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ} {j : Bool}

open Control
/-- Even if every call was initially enabled, two nonmember March
advances are 132 calls apart. Old age never decreases on this stretch.
One physical Purge search can hide at most four such advances. -/
def MeterGoal : Prop :=
  ∀ {p : Design} {δ : ℝ} (r : Stage p δ) {x : ℤ} {v t : Time},
    funded r.s → (h : Locus.Holding r.A x v t) →
    (atCell r.A ⟨x,t⟩).kind ≠ .member →
    let a := (atCell r.A ⟨x,v⟩).age.val
    let b := (atCell r.A ⟨x,t⟩).age.val
    a ≤ b ∧ 132*b ≤ 132*a+h.n+132 ∧ (t ≤ v+266*r.s.high → b ≤ a+4)

end
end Gacs.Paper.Frontier.Cradle.Splice

