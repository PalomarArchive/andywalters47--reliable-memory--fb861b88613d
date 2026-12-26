module

public import Gacs.Paper.Frontier.WorkBandLastRow

/-! §16.4. A surviving strip covers the individual clocks through its last available observation. A capture after the high row must occur strictly after the decision boundary. -/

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
variable (b : Stretch j o lo hi pivot)
include b

theorem untilEnd (dry : j.clearBand o lo t) : j.pitchGuard o lo t := by
  intro k on q date
  rcases le_total q hi with now|after
  · exact b.strip.safe k on _ ⟨date.1,now⟩
  have mem := b.strip.rows hi ⟨le_self_add.trans b.time,le_rfl⟩
  apply Fourteen.cover
  rintro w low high ⟨z,loc,bad⟩
  have lb : lo < w+3*j.s.high := by
    change q < w+4*j.s.high at low
    rw [show w+4*j.s.high = w+3*j.s.high+j.s.high by ring] at low
    exact lt_of_add_lt_add_right ((b.time.trans after).trans_lt low)
  exact dry z (j.within_arm (j.row_resident mem on) loc) w lb
    (high.trans (add_le_add_left date.2 _)) bad

theorem postCut (room : Lift21.wideEnough ≤ j.s.plan.R)
    (paid : lo+(lead j.s:Time)*j.s.high ≤ hi)
    (dry : j.clearBand o lo (splitEnd j.s hi)) (active : j.undoomed o hi) :
    ∃ c, hi < c ∧ c ≤ splitEnd j.s hi ∧ captures j.r j.h o c := by
  obtain ⟨z,c,near,next,bound,_,old,cap⟩ := (b.strip.expand fun y g t l h => dry y g t l (h.trans (add_le_add_left (FinishSpan.end_later j.s hi) _))).physical_capture room paid dry b.late active
  refine ⟨c,?_,bound,cap⟩
  by_contra! earlier
  have close : c ≤ z+2*j.s.high := by
    rw [two_mul,←add_assoc]
    exact earlier.trans (near.le.trans le_self_add)
  exact (cap.2.1 z next.le close).2.not_high old

end Cycle

end
end Gacs.Paper.Frontier.WorkBand
