module

public import Gacs.Paper.Frontier.WorkBandStageWord

/-! §19.5. The complete low and parity halves written by each actual recheck are the canonical encoding of the two-band read at the start of that repetition. A subsequent tally must still use the preserved blocks. -/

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

def stored (s : Level) (h : Fin 6) (v : Fin 3) :=
  pulseStart s h v + 3*(shape s v).duration

include b
theorem singleCheck (obs : Serving.Bounded j o lo hi c floorAge topAge) (h : Fin 6) (v : Fin 3)
    (bottom : floorAge ≤ readAge j.s h v)
    (top : stored j.s h v ≤ topAge) :
    Ribbon.wordAt (checks j.s) (degree j.s a.degree) (Slot.check v.val)
      (Serving.snap j o c (stored j.s h v)) =
    Ribbon.canonical a.scale (Ribbon.readBand (a.headerWidth j.n) (bank h)
      (Serving.snap j o c (readAge j.s h v))) := by
  have high : pulseStart j.s h v ≤ topAge := (Nat.le_add_right _ _).trans top
  obtain ⟨_,le,late,_⟩ := between a j h v
  have low : floorAge ≤ pulseStart j.s h v :=
    ((bottom.trans le).trans late).trans (Nat.le_add_right _ _)
  have eq := Ribbon.writeBack a.scale _ _ (by unfold Slot.check;omega :
      Slot.check v.val < 40) (stagedWord a j b obs h v bottom high) (checkPlayed a j b obs h v low top)
  rw [zero_add,Serving.trace] at eq
  exact eq

omit b in
theorem writtenCheck (entry : Serving.Deck j o lo hi pivot (enter j.s)) (obs : Serving.Bounded j o lo hi c (enter j.s) (Warp.ready (localVisit j.s 0))) (h : Fin 6) (v : Fin 3) :
    Ribbon.wordAt (checks j.s) (degree j.s a.degree) (Slot.check v.val)
      (Serving.snap j o c (stored j.s h v)) =
    Ribbon.canonical a.scale (Ribbon.readBand (a.headerWidth j.n) (bank h)
      (Serving.snap j o c (readAge j.s h v))) := by
  exact singleCheck a j entry obs h v (between a j h v).1
    ((stageEdges a j entry h v).2.1.trans (between a j h v).2.2.2)

end Legal
end Cycle

end
end Gacs.Paper.Frontier.WorkBand


