module

public import Band21.Pin
public import Gacs.Paper.S19.Half

/-! §19.5 at the actual impression caller. Keep the last strict capture
when one is available. Physical noncoverage refers to the linked body
itself, with an explicit interval on a clean half of the loss. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open Eleven Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open WorkBand.Cycle
open scoped Classical
noncomputable section

variable {g : Goal} (j : MachineStage g) (o : ℤ)

structure RecentStamp (c v : Time) : Prop where
  stamp : captures j.r j.h o c
  strict : c < v
  recent : v ≤ c+2*j.s.next.high

structure LastStamp (c v : Time) : Prop extends RecentStamp j o c v where
  final : ∀ u, c < u → u < v → ¬captures j.r j.h o u

def RawPrint (c : Time) := content j.r.tracks (block j.s j.L j.h o c)

def UpperCut (u v : Time) : Prop :=
  u < v ∧ v ≤ u+j.s.next.high ∧ candidate j.r j.h o u ∧
    members j.r j.h o u ∧ highRow j.r j.h o u

structure GapDates (r v : Time) : Prop where
  recent : v ≤ r+2*j.s.next.high
  finish : r+Nineteen.lookback j.s ≤ v
  gap : ∀ t, r < t → t < r+Nineteen.lookback j.s → ¬candidate j.r j.h o t

def HalfClean (r b : Time) : Prop :=
  (b = r ∨ b = r+halfRead j.s) ∧
    j.clearBand o (b+32*j.s.high) (b+halfRead j.s-32*j.s.high)

def InteriorDate (s : Level) (b t : Time) : Prop :=
  b+60000000*s.high ≤ t ∧ t+32*s.high ≤ b+halfRead s

def MissingBody (b : Time) : Prop :=
  ∀ t, InteriorDate j.s b t → ¬cohort j.r j.h o t

structure BodyLoss (r v : Time) : Prop extends GapDates j o r v where
  half : ∃ b, HalfClean j o r b ∧ MissingBody j o b

def StampClass (c v : Time) : Prop :=
  (∃ r, c ≤ r ∧ BodyLoss j o r v) ∨
  (linkedDates j.r j.h o c v ∧ RawPrint j o c = j.U.L.vacancy.vac ∧
    ∃ u, c < u ∧ UpperCut j o u v)

def FirstClass (a v : Time) : Prop :=
  ∃ z, a < z ∧ z ≤ v ∧ v ≤ z+j.s.next.high ∧ candidate j.r j.h o z ∧
    (∀ t, z ≤ t → t < v → candidate j.r j.h o t → ¬patient j.r j.h o t) ∧
    (UpperCut j o z v ∨
      (vacantBefore j.r j.h o z ∧
        ((Nineteen.lookback j.s:Time) ≤ z ∧ BodyLoss j o (z-Nineteen.lookback j.s) v ∨
          z < (Nineteen.lookback j.s:Time))))

def LossWindow (e : j.New) : Prop :=
  (∃ c, LastStamp j e.x c e.v ∧ StampClass j e.x c e.v) ∨
  ((¬∃ p, RecentStamp j e.x p e.v) ∧ FirstClass j e.x e.a e.v)

def WindowCheck : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → ∀ e : j.New,
    j.flanked e.x e.a → LossWindow j e

abbrev LossRest : Prop :=
  ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
    ∀ e : j.New, ¬ Ordinary g j e.x e.v → ¬ DryOld j e.x e.v → ¬ Renewed j e.x e.v →
      ¬ FreshReturn j e.x e.v → SpentAfter j e.x e.v → NoEarly j e.x e.v →
      DrySpent j e.x e.v → LossWindow j e → sealedRead (g:=g) j e

def LossGoal : Prop := WindowCheck ∧ (LossRest → BandRest)

end
end Gacs.Paper.Frontier.Cradle.Glass
