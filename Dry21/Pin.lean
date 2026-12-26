module

public import Estuary23.SealVote23
public import Gacs.Paper.Frontier.RainGlassResidualGoal

/-! §19.5 and §20.3. The dry, continuously full case of the real later birth query.
The rest retains the vote that issued the original impression. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open Eleven Twelve Thirteen Nineteen Gacs.Paper.Uniform
open WorkBand.Cycle
open scoped Classical
noncomputable section

def DryOld {g : Goal} (j : MachineStage g) (x : ℤ) (v : Time) : Prop :=
  ∃ t₀ : Time, 4*j.s.high ≤ t₀ ∧ t₀+2*j.s.next.high = v ∧
    j.clearBand x t₀ v ∧ ∀ t ∈ Set.Icc t₀ v, cohort j.r j.h x t

def DryExclusion : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, ¬ DryOld j e.x e.v

abbrev RestrictedLateRest : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, ¬ Ordinary g j e.x e.v → ¬ DryOld j e.x e.v → sealedRead (g:=g) j e

def DryOldGoal : Prop := DryExclusion ∧ (RestrictedLateRest → LateRest)

end
end Gacs.Paper.Frontier.Cradle.Glass
