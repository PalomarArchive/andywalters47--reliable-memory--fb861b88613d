module

public import Gacs.Paper.Frontier.WorkBandQuietWindow

/-! §19.5. On the actual staggered row, every tap of a loaded argument throughout the sending interval reads its own decoder's end value. This includes repeated visits at the same age and prior queued reads. -/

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
include b dates

theorem atSend (r y : Fin 3) (i : Fin (wordLength j.s))
    (start : lowAge ≤ jobBegin j.s r y) (stop : resetAge j.s r ≤ highAge)
    (range : t ∈ Set.Icc lo hi)
    (early : sendAge j.s r ≤ heightAt j o i.val t)
    (before : heightAt j o i.val t < resetAge j.s r) :
    (Post.memory j o i.val t).narrow (argumentAddr y).val =
      Serving.trace j o c (jobBegin j.s r y) (0+jobCost j.s) i.val (argumentAddr y).val := by
  have site := onTape a j (i:=i)
  obtain ⟨_,paid,_⟩ := jobDates a j b.room r y
  have left : lowAge ≤ jobEnd j.s r y := start.trans (jobSpan a j r y).2.1
  have past := paid.trans early
  have span := past.trans before.le
  have le := Serving.beforeAt b dates site left (span.trans stop) range past
  obtain ⟨last,age,_⟩ := dates.cut i.val site _ (left.trans span) stop
  have hi' : t ≤ c i.val (resetAge j.s r) := by
    by_contra! bad
    have warm := b.heated site last.1 last.2 ((left.trans span).trans_eq age.symm)
    exact before.not_ge (age.ge.trans (b.strip.monotone site warm.le bad.le range.2))
  rw [Serving.trace,Serving.snap,ite_eq_left (pinOwned y),zero_add]
  exact Serving.unchanged b dates site left stop (deliveryKept a j b r y i) le hi' span
end Cycle

end
end Gacs.Paper.Frontier.WorkBand
