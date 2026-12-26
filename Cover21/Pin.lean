module

public import Renewal21.Pin
public import Dry21.Reset
public import Gacs.Paper.Frontier.CradleDatedGoal

/-! §20.3. The early row and the lower clear band are independent premises.
At a real later reading they force a physical conversion with a common
voting date. The residual still requires the entire impression. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open Eleven Twelve Thirteen Fourteen Fifteen Nineteen Twenty Gap15 Seventeen Seventeen.Locus
open WorkBand.Cycle
open scoped Classical
noncomputable section

variable {g : Goal} (j : MachineStage g) (o : ℤ)

structure EarlyWindow (d w v : Time) : Prop where
  dry : j.clearBand o d v
  paid : d+attribSpan j.s+56000010*j.s.high ≤ w
  warm : j.warmStart o w
  opening : openingAge j.r j.h o w
  long : w+j.s.next.high ≤ v

/-- The center at the actual read is held from the previous switch.
The call uses the real neighbors at that date. -/
structure TerminalRead (x : ℤ) (t c : Time) : Prop where
  prior : ∃ p, switch j.h x p ∧ Seven.nextSwitch j.h x p c ∧ p < t ∧ j.h x t = j.h x p
  lag : t+j.s.low/4 ≤ c
  call : Ten.produced j.M.L j.M.Tr (Ten.neighborhood j.M.L j.M.B (atTime j.h t) x) (j.h x c)
  member : belonging j.A o x c
  base : Twelve.colony x (atCell j.A ⟨x,t⟩).toHead = o
  stock : Mature (atCell j.A ⟨x,t⟩) 0

def DatedCover (d w v : Time) : Prop :=
  EarlyWindow j o d w v ∧
  ∃ c ∈ Set.Ioc w v, j.physicalConversion o c ∧
    ∃ (a t r : Time) (x : ℤ), w < a ∧ c = a+2000000*(j.s.Q:Time)*j.s.high ∧
      t < c ∧ c < t+j.s.high ∧ TerminalRead j o x t c ∧
      a+267*j.s.high < r ∧ r+oldLag j.s j.s.Q = t ∧
      Splice.Voted j o a r (atCell j.A ⟨x,t⟩).color

def EarlyCover (v : Time) : Prop :=
  ∀ d w, EarlyWindow j o d w v → DatedCover j o d w v

def EarlyCoverGoal : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, EarlyCover j e.x e.v

abbrev CoverRest : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, ¬ Ordinary g j e.x e.v → ¬ DryOld j e.x e.v → ¬ Renewed j e.x e.v →
      EarlyCover j e.x e.v → sealedRead (g:=g) j e

def CoverGoal : Prop := EarlyCoverGoal ∧ (CoverRest → RenewalRest)

end
end Gacs.Paper.Frontier.Cradle.Glass
