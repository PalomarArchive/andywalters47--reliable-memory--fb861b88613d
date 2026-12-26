module

public import Gacs.Paper.Frontier.ShelterSixGoal
public import Gacs.Paper.Frontier.ColumnDamage
public import Gacs.Paper.Gap15.ClockReserve

/-! §§17.2, 19.7, 20.2. One pair of consecutive symbols absorbs
the left boundary. One more pair absorbs all damaged columns and
their full causal cones. Use the same two pairs for all banks. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Curtain
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Parity Live.Parity.Height
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
variable {D : Design} {δ : ℝ} {j : Stage D δ} {e : j.RecoveryWindow}
    {k i l r : ℕ} {s : Level} {t v a b u w : Time}

def radius := Twelve.reach + 1000000000

def carries (e : j.RecoveryWindow) (k : ℕ) (a t : Time) :=
  MemberRun j.A (point j e.y k) a t ∧
    (∀ u ∈ Set.Ico a t, heightAt j e.y k u < j.s.U-1) ∧
    ∀ u ∈ Set.Ico (j.pinTime a Twelve.reach) t,
      (j.A.F (j.h (point j e.y k) u)).frozen.val = 0

def Target : Prop :=
  ∀ {D : Design} {δ : ℝ} {j : Stage D δ} {e : j.RecoveryWindow} {i t r},
    Scale j.s.plan r → Lift21.wideEnough ≤ j.s.plan.R → j.s.plan.h = 129 →
    Ascent e i t →
    ∃ scar : Fin 2 → ℕ, ∀ p, Twenty.outside scar p → p < checks j.s + 8 →
      ∀ bit, bit < 54*j.s.P → ∀ a b, e.u ≤ a → a+2*j.s.high ≤ b → b < t →
        ¬risk e a b → carries e (54*j.s.P*p+bit) a t

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Curtain

