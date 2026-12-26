module

public import Gacs.Paper.Frontier.WorkBandAtSend
public import Gacs.Paper.Frontier.RecoverPhysical

/-! §§11.6, 19.1, 19.5. A corrected receiver installed at any height delivers the two-band normalized word to every pitch during each sending window. No assumption on either input band, shared clock, successful reader or future output. A literal implementing the receiver remains required. -/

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
open scoped Control
variable {installed : Literal (Receiver.plan 305) 128} {g : Goal} {K : ℕ}
    (a : Assembly.Sized g K installed) {δ : ℝ} (j : Stage a.design δ)
    {lowAge highAge : ℕ} (b : Serving.Deck j o lo hi pivot lowAge)

variable {c : ℕ → ℕ → Time} (dates : Serving.Bounded j o lo hi c lowAge highAge)
include b

theorem slotWindow (r y : Fin 3) :
    Serving.Window j.s (sourceRail y) (Slot.arg y.val) (jobBegin j.s r y) := by
  have back : jobEnd j.s r y ≤ sendAge j.s r := (jobDates a j b.room r y).2.1
  have stop := (interval j.s r b.room).2.2.1
  rw [sendAge,Desk.begin] at back
  rw [resetAge] at stop
  refine ⟨sourceFit y,by unfold Slot.arg;omega,(jobSpan a j r y).1,?_,
    fun i _ => scheduledReader a j b.room r y i⟩
  change jobEnd j.s r y < j.s.process
  omega

include dates

theorem playsAt (r y : Fin 3) (start : lowAge ≤ jobBegin j.s r y) (stop : resetAge j.s r ≤ highAge) :
    playsReader j.s y (Serving.trace j o c (jobBegin j.s r y)) 0 := by
  have e : jobEnd j.s r y ≤ sendAge j.s r := (jobDates a j b.room r y).2.1
  have u : sendAge j.s r ≤ resetAge j.s r := by
    unfold sendAge Desk.begin resetAge
    have := (interval j.s r b.room).2.2.2
    omega
  have turn := Serving.physical a j b dates (slotWindow a j b r y) start (e.trans (u.trans stop))
  have link : Receiver.out (Slot.arg y.val) = argumentAddr y := by
    fin_cases y <;> rfl
  rw [link] at turn
  exact turn

theorem sendCorrected (r y : Fin 3) (i : Fin (wordLength j.s))
    (start : lowAge ≤ jobBegin j.s r y) (stop : resetAge j.s r ≤ highAge)
    (range : t ∈ Set.Icc lo hi)
    (early : sendAge j.s r ≤ heightAt j o i.val t)
    (before : heightAt j o i.val t < resetAge j.s r) :
    (Post.memory j o i.val t).narrow (argumentAddr y).val =
      Ribbon.normalized (a.headerWidth j.n) (sourceRail y)
        (Serving.snap j o c (jobBegin j.s r y)) i := by
  have out := Ribbon.readerJob a.scale (a.headerWidth j.n) (playsAt a j b dates r y start stop)
    ((sourceFit y).trans (by decide : 30 < 40)) i
  exact (atSend a j b dates r y i start stop range early before).trans out
end Cycle

end
end Gacs.Paper.Frontier.WorkBand
