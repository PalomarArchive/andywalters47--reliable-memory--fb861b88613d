module

public import Gacs.Paper.Frontier.WorkBandReaderWord
public import Gacs.Paper.Frontier.ReceiptCodeTape
public import Gacs.Paper.Frontier.RecoverInvoice
public import Gacs.Paper.Frontier.RecoverPair

/-! §19.5. The real decoder instructions determine an argument register. Only the physical connection to its two source bands and the value held after the last instruction are needed. Scratch before the first instruction is unconstrained. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Fourteen Fifteen
open Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}


namespace Cycle
open Stage.Pending Loading


open Live.Parity.Height Live.Recover
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)

def argumentAddr (y : Fin 3) : Test.Point.Addr :=
  ⟨Live.low (Slot.arg y.val),by fin_cases y <;> decide⟩

theorem argumentFit (y : Fin 3) : (argumentAddr y).val < 60 := by
  fin_cases y <;> decide

def tiedRaw (o : ℤ) (lo hi : Time) (y : Fin 3) (x : Parity.Plane) :=
  ∀ i lane, Post.uses j.s i lane →
    x i (Slot.box (sourceRail y) lane) =
    rawAt a j o lo hi i (Slot.box (sourceRail y) lane)

/-- A re-encoded register may differ from the initial codeword. The
two must agree after reading, including on a zeroed or malformed block. -/
def tied (o : ℤ) (lo hi : Time) (y : Fin 3) (x : Parity.Plane) :=
  Ribbon.readBand (a.headerWidth j.n) (sourceRail y) x =
    Ribbon.readBand (a.headerWidth j.n) (sourceRail y) (rawAt a j o lo hi)

theorem tiedRaw.represented (y : Fin 3) {x : Parity.Plane}
    (h : tiedRaw a j o lo hi y x) : tied a j o lo hi y x :=
  Ribbon.shifted (a.headerWidth j.n)
    (Post.packed (s:=j.s) (t:=sourceRail y) (u:=sourceRail y) a.scale h)

abbrev wordLength (s : Level) := Recover.panel s Access.fixed
abbrev jobCost (s : Level) := Ribbon.duration s (wordLength s)
abbrev playsReader (s : Level) (y : Fin 3) (x : Parity.Trace) (k : ℕ) :=
  Plays (carrierWidth s) x k (jobCost s)
    (Ribbon.decoder s (wordLength s) (sourceRail y) (argumentAddr y))

theorem readerBit (y : Fin 3) {x : Parity.Trace} (p : playsReader j.s y x k)
    (raw : tied a j o lo hi y (x k)) (i : Fin (wordLength j.s)) :
    x (k+jobCost j.s) i.val (argumentAddr y).val =
      Upper.readBit (Desk.narrow (Desk.raw (message a.frame j.n (bareMachine a j o lo hi)) y.val)) i.val := by
  unfold tied at raw
  rw [sourceBit]
  have bit := Ribbon.readerJob a.scale (a.headerWidth j.n) p
    ((sourceFit y).trans (by decide : 30 < 40)) i
  unfold Ribbon.normalized at bit ⊢
  rw [raw] at bit
  exact bit

end Cycle

end
end Gacs.Paper.Frontier.WorkBand
