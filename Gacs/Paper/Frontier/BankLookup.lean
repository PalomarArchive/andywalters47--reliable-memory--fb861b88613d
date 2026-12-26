module

public import Gacs.Paper.Frontier.BankFiring

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Banks
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity Stage Stage.Ballot
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 3800
set_option maxHeartbeats 1100000

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {lo hi t v q : Time}
    {i k pivot : ℕ} {r : Fin 3}

open Loading.Serving Pulse Pulse.BusRun
open scoped Control
variable (b : Stretch j o lo hi pivot)
variable {d e n u z l : ℕ}
open Parity.Height Cycle.Deposit

open Live.Protection
variable {s : Level} {x : Ten.Input j.U.S}

open Live.Recover
include b

/-- The complementary read job is executed on each pass even though
the staged control digits need not describe a valid control state. -/
theorem playing (r : Fin 3) : Single.readJob j.s (series a j o lo hi (lit j.s r)) := by
  refine Ribbon.decoder_plays (s:=j.s) (x:=series a j o lo hi (lit j.s r)) (t:=0)
    (d:=Receiver.out resultSlot) (l:=Slot.buffer) a.scale a.width ?_
  obtain ⟨bstart,bactive,btime,bcopy,bdormant,bread,bwait,bwrite,bend,bcombine,bfull,bpay,bpos⟩ := sequence j.s r
  have m := finished a j r
  refine steps a j b (n:=lit j.s r) (u:=ranCost j.s)
    (job:=Ribbon.clipped j.s (Recover.panel j.s Access.fixed) Slot.buffer (Receiver.out resultSlot))
    (service a j b (p:=r)) m.2.1 (m.2.2.2.trans (bend.trans bcombine))
    ((Nat.le_add_right _ _).trans (bcopy.le.trans m.1)) m.2.2.2 ?_ ?_
  · exact fun z _ => Ribbon.clippedSafe (s:=j.s) (d:=Receiver.out resultSlot) (l:=Slot.buffer)
      a.scale a.width (a.headerWidth j.n) (by decide) (Receiver.below (by decide)) z
  exact fun _ h _ _ lo hi => fireOnce m.2.2.1 h lo hi

end
end Gacs.Paper.Frontier.WorkBand.Banks
