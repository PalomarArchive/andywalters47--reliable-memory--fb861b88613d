module

public import Gacs.Paper.Frontier.ReadDamaged
public import Gacs.Paper.Frontier.CrossingGoal

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Deposit
open Eleven Twelve Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Parity Live.Parity.Height
open scoped Classical
noncomputable section
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
  {δ : ℝ} (j : Stage a.design δ)

abbrev packet := Ribbon.utilPacket a.frame j.n a.scale

def rail (o : ℤ) (date : Time) (slot : ℕ) : Twenty.symbols (packet a j) :=
  Header.read (checks j.s) (degree j.s a.degree) (54*j.s.P) (Live.low slot)
    (Live.high slot) 0 (Ribbon.narrowRows (Ribbon.sites a.frame j.n
      (Nineteen.block j.s j.L j.h o date)))

def body (z : j.U.S) : Ribbon.ScalarData j.s a.degree :=
  Ribbon.scalarInput j.s a.degree (false,z.2)

def pulse (z : j.U.S) : Ribbon.ScalarData j.s a.degree :=
  Ribbon.pins (fun i => if i.val = Binary.width j.s.next+(Ribbon.Solo j.s).utility
    then z.1 else false)

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Deposit
