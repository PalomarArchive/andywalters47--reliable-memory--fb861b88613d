module

public import Gacs.Paper.Frontier.ShelterSafe

/-! §§8.11,17.2,19.5. Two honest staggered executions on a real
damaged work period. The dates of service come from the local rule,
independently of what the receiver eventually reads from memory. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
variable {D : Design} {δ : ℝ} {j : Stage D δ} (e : j.Task)
    {r k : Fin 3} {i : ℕ} {t v a b : Time}

variable (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} (e : j.Task)

/-- Include the actual reset age. Do not ask for an initial tape or
the decoded content of the messages as evidence of local service. -/
def Execution (r : Fin 3) (boot : ℕ → ℕ) (stop : ℕ) :=
  (∀ i < j.s.Q, e.u ≤ boot i ∧ (boot i : Time) ≤ stop ∧
    switch j.h (point j e.x i) (boot i) ∧
    heightAt j e.x i (boot i) = resetAge j.s r+1) ∧
  (stop:Time) ≤ e.v ∧
  ∀ notice tag,
    let w : Slice := ⟨fun x => boot x.toNat,stop,notice,tag⟩
    localCalls g e w ∧ paid g e w

def TimeGoal : Prop :=
  ∀ g {j : Stage (Assembly.receiver.design g) g.val} (e : j.Task),
    Protected e → ∃ skip : Fin 3, ∀ r, r ≠ skip → ∃ boot stop, Execution g e r boot stop

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
