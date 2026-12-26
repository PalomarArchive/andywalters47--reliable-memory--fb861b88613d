module

public import Wait.Column
public import Vote.Chosen

/-! CLAUDE_1, 23 December 2026. §§17.5, 19.11–12, 20.2. The joint: two undamaged passes that end with one
computed header, and at most one strike anywhere in the waiting period, leave the voted word for the next
capture. Nothing is asked of the date of the strike or of the marks it leaves. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter
open WorkBand.Cycle.Deposit.Charge
variable {g : Goal} {j : MachineStage g} {a b t u z w snap : Time} {i m n : ℕ}
  {q : j.RecoveryWindow} {scar : Fin 2 → ℕ} {z₀ : Ten.Input j.U.S} {r : Fin 3}

theorem bit_symbol (x : j.U.S) (f : Scalar.Symbols j.s) (c : Scalar.Bits j.s (Ribbon.receiver305 g).degree) :
    WorkBand.Banks.atBit (Ribbon.receiver305 g) j f c
      ((WorkBand.Cycle.Deposit.packet (Ribbon.receiver305 g) j).code.encode
        (Ribbon.scalarInput j.s (Ribbon.receiver305 g).degree x)) =
      Ribbon.symbols j.s (Ribbon.receiver305 g).scale x f c := by
  change RS.Stripes.stripe (RS.Stripes.encode (degree j.s (Ribbon.receiver305 g).degree)
    (Header.identity (checks j.s) 1) (header_room j.s (Ribbon.receiver305 g).scale)
    (Ribbon.scalarInput j.s (Ribbon.receiver305 g).degree x) f) 0 c = _
  rw [RS.Stripes.encode,RS.Stripes.parallel,RS.Stripes.stripe_bundle]
  exact congrFun (congrFun (congrArg (RS.binaryCode (n:=checks j.s) (t:=4)
    (degree j.s (Ribbon.receiver305 g).degree) (header_room j.s (Ribbon.receiver305 g).scale)).encode
      (Ribbon.labels (Ribbon.receiver305 g).scale x)) f) c

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.bit_symbol
