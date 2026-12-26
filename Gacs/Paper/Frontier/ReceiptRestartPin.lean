module

public import Gacs.Paper.Frontier.ReceiptHoldPin
public import Gacs.Paper.Frontier.ReceiptDrainConflict
public import Gacs.Paper.Frontier.ReceiptTransitHold

/-! §18.4. Physical restart with old dates and gaps. Positive pin, VERIFIER #4289. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access Template
open Fourteen Fifteen Seventeen Stage Stage.Ballot
open Live.Mail Live.Mail.Drain ClearLine

namespace Reserved
set_option maxRecDepth 3000

def Restart : Prop :=
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) (src dst : ℕ → ℤ)
    (k : Bool) (f : Live.Field) (lo hi w : Time),
    Route a j src dst k f lo hi → seedSafe a j src dst k f lo hi →
    ¬ encounter a j src dst k f lo hi →
    (∀ n, n < j.s.Q → ∀ t ∈ Set.Icc lo hi, ageAt j (src n) t < j.s.growing) →
    (∃ (root : ℤ) (a b : Time) (head n : ℕ), j.BodyStrip root a b head ∧
       n < j.s.Q ∧ src (j.s.Q-1) = Nineteen.place j.s root n ∧
       EarlyStrip.margin j a ≤ lo ∧ hi ≤ b ∧
       ∀ v ∈ Set.Icc lo hi, (stateRow j.r j.h root v n).age.val ≤ Gap15.stopAt j.s) →
    lo+j.s.high ≤ w → w+5000*(j.s.Q:Time)*j.s.high+j.s.high ≤ hi →
    let L := journal a j src dst k f
    let q := (j.s.Q:ℤ)
    ∃ u t, lo ≤ u ∧ w < u+j.s.high ∧ w < t ∧
      t ≤ w+5000*(j.s.Q:Time)*j.s.high+j.s.high ∧
      PhysicalRead j.A (src (j.s.Q-1)) u t ∧ L u (q-1) = none ∧
      L u (q-2) = none ∧ (L u q = none ∨ ∃ p, L u q = some p ∧ p.home = 0) ∧
      (∃ p, L t (q-1) = some p ∧ p.home = q-1)

/-- The unchanged elapsed transit guarantee for an individual fresh item.
The active route above supplies Service. This part prices delivery after issue. -/
def Transit : Prop :=
  ∀ {s : Level} {S D : Type} {A : Scene s S D} {lo hi w : Time}
    {axis : ℤ → ℤ} {takeAt : ℤ → S → Option Token} {p : Token} {q : ℤ},
    Service A axis takeAt lo hi q → Launch A axis takeAt w p → lo ≤ w →
    w+17*(q.toNat:Time)*A.M.P.upper ≤ hi →
    ∃ t ∈ Set.Icc w (w+17*(q.toNat:Time)*A.M.P.upper),
      lane A axis takeAt t (q+p.home) = some p

/-- §18.4 → Frontier.frozenClear. Replaces the 17Q+1 opening in OrderTarget
on the candidate from LeaseTarget. An interior hole requires the bounded
head reservation, which can spend time waiting for the real local age to
advance. No selected stamp, schedule, clean queue, per-call release,
non-repetition of a date, or synchronized observations are presumed.

This pin requires the actual active Route, oriented seedSafe, absence of
a nonterminal encounter, active sender ages before growth, and one warm
pre-shrink sender strip at its last address. On the way to frozenClear
the remaining obligations are the receipt log, Channels (span, body,
empty, frequent, reads, early, routes), startBirth, the common agenda
and initial hearing off the allowed exceptions, and each donor case.
Those cases need silence and invisibility or the actual matched donor
at the first agreed date, adjacency and control listening, strips, service,
warm contact and two receiver dwells, rims, placement, in-transit order,
age and storage. Connecting this release still needs the revised renewal
and transport charges, preservation on both orientations and common read.
The struck frozenIsland case is separate. -/
def RestartTarget : Prop := LeaseTarget ∧ Restart ∧ Transit

end Reserved

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime




