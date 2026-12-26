module

public import Lane22.Pin
public import Gacs.Paper.S17.LeaderPersistence
public import Gacs.Paper.Gap15.Quiet

/-! §20.3. One recent mature germ at a protected inner pitch. No
standing or isolation conclusion is included in the physical test. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gap15 Seventeen.Locus
open Stage WorkBand.Cycle
open scoped Classical Control
noncomputable section
set_option exponentiation.threshold 6000

def RecentGerm {g : Goal} (j : MachineStage g) (e : j.New) : Prop :=
  ∃ P w : Time, ∃ k : ℕ,
    10*j.s.high ≤ P ∧ w = P+4200*halfRead j.s ∧ w ≤ e.v ∧ e.v ≤ P+reachSpan j.s ∧
    k < j.s.Q ∧ Quiet j.s j.L j.h (Nineteen.place j.s e.x k) P w ∧
    let cell := atCell j.A ⟨Nineteen.place j.s e.x k,w⟩
    Mature cell (15000000*j.s.Q) ∧ cell.kind = .germ ∧ cell.addr.val = (k:ℤ)

def GermRest : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, ¬LinkedLast j e → ¬RecentGerm j e → Newborn.originAt j e

def GermCase : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, RecentGerm j e → Newborn.originAt j e

theorem restore_recent_germ (paid : GermCase) (rest : GermRest) : UnlinkedRest := by
  intro g j init seen e unlinked
  by_cases recent : RecentGerm j e
  · exact paid g j init seen e recent
  exact rest g j init seen e unlinked recent

end
end Gacs.Paper.Frontier.Cradle.Glass
