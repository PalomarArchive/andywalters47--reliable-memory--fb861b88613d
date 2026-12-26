module

public import Gacs.Paper.Frontier.RecoverHardware

/-! §§11.6 and 19.1. The 48 reductions, at most 81,524 field instruction slots including admission, and the entire validator fit setup 305 at every installed height. The all-zero case is visibly normalized to the false-color birth control. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Ribbon
open Gacs.Strong (Word)
open Twelve RS
noncomputable section
open scoped Classical
set_option synthInstance.maxSize 1024

open Eleven Gacs.Paper.Uniform Live Live.Parity Live.Parity.Height Live.Recover Live.Recover.Tree
set_option maxRecDepth 3000
variable {s : Level} {r l t : ℕ} {d : Test.Point.Addr} {x : Parity.Trace}

theorem metered (s : Level) :
    decodeTime (checks s) (54*s.P) = Recover.ticks s (1+Tape.solver.instructions) := by
  rw [decodeTime,Tape.fee,Tape.sumsUsed,Recover.ticks,sweepTime,sums,carrierWidth,fieldSum,
    show 2*(4:ℕ) = 8 by decide, add_mul 1 Tape.solver.instructions,one_mul];omega

theorem fits (ok : Scale s.plan r) (v : Visit) (place : v.s = s)
    (fund : funded s.plan) (large : scalarPrice Access.fixed s.plan.h ≤ s.plan.a)
    (installed : s.plan.h = 129) (setup : v.setup = 305) :
    2*s.Q + 3*duration s (Recover.panel s Access.fixed) + 2*s.Q ≤ v.code := by
  rw [duration,metered]
  apply completeSlot s Access.fixed ok fund large v place installed setup
  · have := Tape.chargedWork
    unfold localLimit;omega
  exact Test.affording (Nat.zero_lt_succ _)

theorem erasedJob (ok : Scale s.plan r) (room : Room s r)
    (p : Plays (carrierWidth s) x t (duration s (Recover.panel s Access.fixed))
      (decoder s (Recover.panel s Access.fixed) l d)) (source : l < 40)
    (empty : wordAt (checks s) (degree s r) l (x t) = fun _ _ => false)
    (j : Fin (Recover.panel s Access.fixed)) :
    x (t+duration s (Recover.panel s Access.fixed)) j.val d.val =
      Desk.narrow (s:=s) (a:=Solo s) (false,(LetterRead.fallback s.next).val,
        ((Solo s).bus s).join (fun _ => false) (WidthZero.empty _)) j := by
  rw [readerJob ok room p source,normalized,
    shifted room (m:=l) (x:=fun _ _ => false) empty,readBand,noSignal ok]
  exact congrArg (fun z => Desk.narrow (s:=s) (a:=Solo s) z j)
    (erased s (Solo s) (WidthZero.empty s))

end
end Gacs.Paper.Frontier.Ribbon

