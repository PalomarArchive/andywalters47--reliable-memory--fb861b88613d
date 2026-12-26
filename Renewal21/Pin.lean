module

public import Dry21.Pin
public import Gacs.Paper.Gap15.ClockDoomSite

/-! §19.5 and §20.3. A member obtained from a live nonmember at the actual
preceding switch is a physical conversion. A latent installation is excluded. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open Eleven Twelve Thirteen Fourteen Fifteen Nineteen Twenty Gap15
open WorkBand.Cycle
open scoped Classical
noncomputable section

def Stage.physicalConversion {p : Design} {δ : ℝ} (j : Stage p δ) (o : ℤ) (t : Time) : Prop :=
  ∃ i < j.s.Q, ∃ d : Time,
    let x := Nineteen.place j.s o i
    switch j.h x d ∧ Seven.nextSwitch j.h x d t ∧ belonging j.A o x t ∧
      (atCell j.A ⟨x,d⟩).kind.live ∧ (atCell j.A ⟨x,d⟩).kind ≠ .member

namespace Cradle.Glass

def Renewed {g : Goal} (j : MachineStage g) (o : ℤ) (v : Time) : Prop :=
  ∃ d u : Time, j.clearBand o d v ∧ d+56000010*j.s.high ≤ u ∧ u < v ∧
    captures j.r j.h o u ∧ (∀ t ∈ Set.Ioc u v, ¬j.physicalConversion o t) ∧
    (j.U.L.present (fromRow j.r j.h o u) ∨ u+j.s.next.high ≤ v ∨
      ∃ w ∈ Set.Ioo u v, captures j.r j.h o w)

def RenewedExclusion : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, ¬ Renewed j e.x e.v

abbrev RenewalRest : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, ¬ Ordinary g j e.x e.v → ¬ DryOld j e.x e.v → ¬ Renewed j e.x e.v →
      sealedRead (g:=g) j e

def RenewalGoal : Prop := RenewedExclusion ∧ (RenewalRest → RestrictedLateRest)

end Cradle.Glass
end
end Gacs.Paper.Frontier
