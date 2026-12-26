module

public import Gacs.Paper.Frontier.RecoverService
public import Gacs.Paper.Uniform.LiveRecoverDispatch

/-! §§13.3,19.1. Bridge from the exact complement requests, including relative ages, to the decoder pulses. The other argument registers, prior legal data and held bits are quiet throughout a pending read. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Ribbon
open Gacs.Strong (Word)
open Twelve RS
noncomputable section
open scoped Classical
set_option synthInstance.maxSize 1024

open Gacs.Paper.Uniform Live Live.Parity Live.Parity.Height Live.Recover
set_option maxRecDepth 3100
variable {s : Level} {r l t k z i : ℕ} {d : Test.Point.Addr}

theorem launchSafe (ok : Scale s.plan r) (installed : s.plan.h = 129) (room : Room s r)
    (source : l < 30) (out : d.val < 60) (t : ℕ) :
    Pulse.safe s.Q (fun i => Receiver.atAge s (Recover.panel s Access.fixed) l d t i) := by
  unfold Receiver.atAge
  by_cases atPulse : (t-2*s.Q)%3=1 ∧
      (t-2*s.Q)/3 < Receiver.limit s (Recover.panel s Access.fixed)
  · simp only [ite_eq_left atPulse]
    exact clippedSafe ok installed room source out _
  simp only [ite_eq_right atPulse]
  exact Pulse.idle

def requested (s : Level) (l b u i : ℕ) :=
  (Receiver.program ⟨s,i,u,.complement,true,whole l,whole b⟩).narrow

theorem clockQuiet {b : ℕ} (ok : Scale s.plan r) (installed : s.plan.h = 129) (room : Room s r)
    (source : l < 30) (dst : b < 30) (on : i < s.Q)
    (free : Recover.Tree.Reserved k) (away : k ≠ 2*b) :
    Pulse.plain (requested s l b t i) ∧ (requested s l b t i).action k = .keep := by
  rw [requested,Receiver.chosen source dst,Int.toNat_natCast]
  exact ⟨(launchSafe ok installed room source (Receiver.below dst) t i on).1,
    Receiver.quietAt free (Receiver.below dst) (by rwa [Receiver.small dst])⟩

theorem firing {b : ℕ} (source : l < 30) (dst : b < 30)
    (e : z < duration s (Recover.panel s Access.fixed))
    (lft : 2*s.Q + 3*z ≤ t) (rgt : t < 2*s.Q+3*(z+1)) :
    requested s l b t i =
      if t = 2*s.Q+3*z+1 then clipped s (Recover.panel s Access.fixed) l (Receiver.out b) z i
      else {} := by
  rw [requested,Receiver.chosen source dst,Int.toNat_natCast]
  exact Receiver.between e lft rgt

end
end Gacs.Paper.Frontier.Ribbon

