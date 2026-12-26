module

public import Gacs.Paper.Frontier.RecoverInvoice
public import Gacs.Paper.Uniform.LiveRecoverEndGuard

/-! §§13.3,19.1. Restrict every decoder job to the real symbol segment. Every one of its commands reads stable old sources inside the colony and leaves both mailbox-link buffers untouched. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Ribbon
open Gacs.Strong (Word)
open Twelve RS
noncomputable section
open scoped Classical
set_option synthInstance.maxSize 1024

open Gacs.Paper.Uniform Live Live.Parity Live.Parity.Height Live.Recover Live.Recover.Tree
set_option maxRecDepth 3100
variable {s : Level} {r l t : ℕ} {d : Test.Point.Addr} {x : Parity.Trace}

theorem canRun (ok : Scale s.plan r) (room : Room s r)
    (source : l < 30) (out : d.val < 60) :
    ∀ z, Pulse.safe (carrierWidth s) (decoder s (Recover.panel s Access.fixed) l d z) := by
  have inside : Recover.panel s Access.fixed ≤ carrierWidth s := by
    rw [carrierWidth,← Height.width s ok,add_mul]
    exact le_trans room (Nat.le_add_right _ _)
  exact Pulse.combine (rawGuard source) (Test.finishGuard inside out)

def clipped (s : Level) (H l : ℕ) (d : Test.Point.Addr) : Job :=
  fun z i => if i < carrierWidth s then decoder s H l d z i else {}

theorem fitsHere (ok : Scale s.plan r) (installed : s.plan.h = 129) :
    carrierWidth s ≤ s.Q := by have := packed s ok installed;omega

theorem clippedSafe (ok : Scale s.plan r) (installed : s.plan.h = 129) (room : Room s r)
    (source : l < 30) (out : d.val < 60) :
    ∀ z, Pulse.safe s.Q (clipped s (Recover.panel s Access.fixed) l d z) := by
  intro z i _
  by_cases h : i < carrierWidth s
  · have fit : 0 + carrierWidth s ≤ s.Q := by simpa using fitsHere ok installed
    have a := Pulse.window (f:=clipped s (Recover.panel s Access.fixed) l d z) fit
      (fun a e => by rw [zero_add,clipped,ite_eq_left e]) (canRun ok room source out z) h
    rwa [zero_add] at a
  exact Pulse.quiet (by rw [clipped,ite_eq_right h])

theorem decoder_plays (ok : Scale s.plan r) (installed : s.plan.h = 129)
    (p : Plays s.Q x t (duration s (Recover.panel s Access.fixed))
      (clipped s (Recover.panel s Access.fixed) l d)) :
    Plays (carrierWidth s) x t (duration s (Recover.panel s Access.fixed))
      (decoder s (Recover.panel s Access.fixed) l d) := by
  intro z a i e k u
  have b := p z a i (e.trans_le (fitsHere ok installed)) k u
  rwa [clipped,ite_eq_left e] at b

end
end Gacs.Paper.Frontier.Ribbon

