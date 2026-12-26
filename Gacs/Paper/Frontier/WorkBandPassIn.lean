module

public import Gacs.Paper.Frontier.WorkBandPassSteps

/-! §19.5. Every Legalize decoder, on both passes and in all three repetitions, writes the corrected prefix at its own completion dates, with the output tied to the input read by that repetition. -/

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
    {floorAge topAge : ℕ} (b : Serving.Deck j o lo hi pivot floorAge)

namespace Legal
variable {d : ℕ} {c : ℕ → ℕ → Time} {h : Fin 6} {u' : Fin 3}

def endRead (s : Level) (h : Fin 6) (v : Fin 3) :=
  readAge s h v + 3*jobCost s

theorem passBounds (h : Fin 6) (v : Fin 3) :
    j.s.compute ≤ readAge j.s h v ∧
    endRead j.s h v + 2*j.s.Q ≤ writeAge j.s h v := by
  have fit := readerFits a j
  have old : j.s.compute ≤ startRead j.s h v := by
    simp only [startRead,cycleAt,enter]
    omega
  rw [endRead,adjacent,readAge]
  omega

theorem between (h : Fin 6) (v : Fin 3) :
    enter j.s ≤ readAge j.s h v ∧
    readAge j.s h v ≤ endRead j.s h v ∧
    endRead j.s h v ≤ writeAge j.s h v ∧
    writeAge j.s h v + (localVisit j.s 0).code ≤ Warp.ready (localVisit j.s 0) := by
  have pay := (passBounds a j h v).2
  exact ⟨by simp only [readAge,startRead,cycleAt];omega, Nat.le_add_right _ _,
    (Nat.le_add_right _ _).trans pay,(Warp.range (localVisit j.s 0) (h,v)).2.2⟩

include b

theorem readSlot (h : Fin 6) (v : Fin 3) :
    Serving.Window j.s (bank h) Slot.decoded (readAge j.s h v) := by
  have a₁ := (Warp.range (localVisit j.s 0) (h,v)).2
  have a₂ := Warp.space (Loading.paid (s:=j.s) 0 b.room)
  have done : writeAge j.s h v < j.s.process :=
    (a₁.1.trans_le a₁.2).trans_le ((Nat.le_add_right _ _).trans a₂.le)
  have both := passBounds a j h v
  refine ⟨bank_small h,by decide,both.1,?_,?_⟩
  · change endRead j.s h v < j.s.process
    omega
  intro i d low high
  change d < endRead j.s h v at high
  rw [readAge] at low
  rw [adjacent] at both
  have f := readVisit j.s i h v b.room
    (show d-startRead j.s h v < (localVisit j.s 0).code by omega)
  rw [show startRead j.s h v + (d-startRead j.s h v) = d by omega] at f
  rw [show 2*j.s.Q + d-readAge j.s h v = d-startRead j.s h v by rw [readAge];omega]
  exact f

variable (obs : Serving.Bounded j o lo hi c floorAge topAge)
include obs

set_option maxRecDepth 3200 in
theorem readInto (h : Fin 6) (v : Fin 3)
    (bottom : floorAge ≤ readAge j.s h v) (top : endRead j.s h v ≤ topAge)
    (i : Fin (wordLength j.s)) :
    Serving.snap j o c (endRead j.s h v) i.val (Live.low Slot.decoded) =
      Ribbon.normalized (a.headerWidth j.n) (bank h) (Serving.snap j o c (readAge j.s h v)) i := by
  have slot := readSlot a j b h v
  have pulse := Serving.physical a j b obs slot bottom top
  have visible := Ribbon.readerJob a.scale (a.headerWidth j.n) pulse
    ((bank_small h).trans (by decide : 30 < 40)) i
  rw [zero_add,Serving.trace,Serving.trace,Nat.mul_zero,add_zero] at visible
  exact visible

end Legal
end Cycle

end
end Gacs.Paper.Frontier.WorkBand


