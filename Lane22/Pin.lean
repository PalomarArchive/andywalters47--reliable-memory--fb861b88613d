module

public import Loss21.Pin
public import Gacs.Paper.Frontier.BirthLifetimeGoal

/-! §20.8. Keep the same creator, color and date requirements at the
actual birth. Restrict them only after excluding a linked last stamp. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open WorkBand.Cycle
noncomputable section

def LinkedLast {g : Goal} (j : MachineStage g) (e : j.New) : Prop :=
  ∃ c, LastStamp j e.x c e.v ∧ linkedDates j.r j.h e.x c e.v

def NoLink : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → ∀ e : j.New, ¬ LinkedLast j e

def UnlinkedRest : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, ¬ LinkedLast j e → Newborn.originAt j e

theorem restore_origin (paid : NoLink) (rest : UnlinkedRest) :
    ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
      ∀ e : j.New, Newborn.originAt j e :=
  fun g j init seen e => rest g j init seen e (paid g j init e)

end
end Gacs.Paper.Frontier.Cradle.Glass
