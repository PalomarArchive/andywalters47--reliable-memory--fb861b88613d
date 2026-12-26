module

public import Gacs.Paper.Frontier.ShelterSlice
public import Gacs.Paper.Gap15.ClockOriginConsecutive
public import Gacs.Paper.S17.RecoveryUse
public import Gacs.Paper.Gap15.ClockBodyDrift

/-! §§17.2, 19.5–7 and 20.2. Choose the age windows of two real
rounds on the protected column. Do not assume any finished round,
alignment, transfer or stored output. A whole colony is required
from the leading quarter to six widths past the collection gate. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
variable {D : Design} {δ : ℝ} {j : Stage D δ} (e : j.Task)
    {r k : Fin 3} {i : ℕ} {t v a b : Time}


def completed := Closed.fromPair j e.x e.a e.u e.v e.openAt e.event

def beginRound (s : Level) (r : Fin 3) := Wave.origin s r + Eval.unit s - 2*s.Q
def endRound (s : Level) (r : Fin 3) := Wave.origin s r + Eval.span s + 2*s.Q

def cleanSpan (q : j.RecoveryWindow) (i : ℕ) (r : Fin 3) :=
  ∃ a b : Time, q.u ≤ a ∧ a < b ∧ b ≤ q.v ∧
    heightAt j q.y i a = beginRound j.s r ∧
    heightAt j q.y i b = endRound j.s r ∧
    j.RimStrip q.y a b i ∧
    (∀ t ∈ Set.Icc a b, members j.r j.h q.y t) ∧
    (∀ w, smudge j.s j.L j.h q.y q.a w → w ≤ b+3*j.s.high →
      w+60000000*j.s.high < a)

def Covers (q : j.RecoveryWindow) : Prop :=
  ∃ i, Core j.s i ∧ ∃ except : Fin 3, ∀ r, r ≠ except → cleanSpan q i r

def cleanBlock := cleanSpan (completed e).window

def Protected : Prop :=
  ∃ i, Core j.s i ∧ ∃ except : Fin 3, ∀ r, r ≠ except → cleanBlock e i r

/-- Upgrade the §17.2 request to the actual closed pair even
if its duration is normal. The old short-pair consumer alone does
not imply this input. -/
def ProtectedGoal : Prop :=
  ∀ {D : Design} {δ : ℝ} {j : Stage D δ} (e : j.Task),
    400000000 ≤ j.s.plan.R → handover j.r j.h →
    (completed e).window.recovery → Protected e

/-- Physical entry to the protected rounds. A duplicate is an accepted capture
even though the decoder did not switch. An intervening full high row suffices. -/
def SpanGoal : Prop :=
  ∀ {D : Design} {δ : ℝ} {j : Stage D δ} (q : j.RecoveryWindow),
    400000000 ≤ j.s.plan.R → captures j.r j.h q.y q.u →
    (∀ i, Core j.s i →
      (∀ t ∈ Set.Icc q.u q.v, (∀ w ∈ Set.Ico q.u t, j.belowAt q.y i w) →
        q.costed i t) →
      ∃ t ∈ Set.Icc q.u q.v, ¬j.belowAt q.y i t) → q.recovery → Covers q

/-- The exact physical pair that could defeat the long-wait test.
No guard, deferred switch, or extra elapsed-time condition is supplied
by the caller. Local recovery and transport remain separate demands. -/
def RepeatGoal : Prop :=
  ∀ {D : Design} {δ : ℝ} {j : Stage D δ} (p : j.Pending)
    {w v a b : Time}, 400000000 ≤ j.s.plan.R → p.Record p.v w v →
    ¬p.roomAt w → p.Successive a b w →
    ∃ q : j.RecoveryWindow, q.y = p.y ∧ q.a = p.a ∧ q.u = a ∧ q.v = w ∧
      (q.recovery → Covers q)

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

