module

public import Gacs.Paper.Frontier.ReceiptSpoolLeader

/-! §18.1. Simultaneous neighbouring commits preserve the address relation. A pending read at an unchanged pitch keeps both permissions. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Twelve
open Gacs.Paper.Uniform.Live.Mail.Drain
namespace Spool
open Mark
set_option maxRecDepth 3200

open ClearLine
variable {q i : ℤ} {x y : Lane} {r : ℤ → Mark} {z : Mark}

def applyRow (q : ℤ) (r : ℤ → Mark) (y : Lane) := fun i => update q i (r i) (y i)

theorem same (q i : ℤ) (m : Mark) (e : cell m = y i) : applyRow q (fun _ => m) y i = m := by
  unfold applyRow
  rw [←e]
  cases m <;> rfl

variable (h : Chart q x r)
   (paid : ∀ i, inside q i → Writes q i r (applyRow q r y i))
include h paid

theorem Chart.apply (legal : scopedRow q y) : Chart q y (applyRow q r y) := by
  refine ⟨⟨fun i a b => (paid i ⟨a,b⟩).valid,?_⟩,?_,legal⟩
  · intro i a b
    have west := (paid i ⟨a,by omega⟩).west b
    have east := (paid (i+1) ⟨by omega,by omega⟩).east (by omega)
    rw [add_sub_cancel_right] at east
    exact (commute b (h.valid ⟨a,by omega⟩) west east).1.2.1
  intro i _
  unfold applyRow
  cases y i <;> cases r i <;> rfl

theorem Chart.remains (on : inside q i) (unchanged : y i = x i)
    (next : Writes q i r z) : Writes q i (applyRow q r y) z := by
  have frozen : applyRow q r y i = r i :=
    same q i (r i) ((h.exactAt i on).trans unchanged.symm)
  obtain ⟨a,b⟩ := on
  refine ⟨next.valid,?_,?_⟩
  · intro pos
    rw [frozen]
    have west := (paid (i-1) ⟨by omega,by omega⟩).west (by omega)
    rw [sub_add_cancel] at west
    exact (commute (by omega) (h.valid ⟨by omega,by omega⟩) west (next.east pos)).2
  intro far
  rw [frozen]
  have east := (paid (i+1) ⟨by omega,by omega⟩).east (by omega)
  rw [add_sub_cancel_right] at east
  exact (commute far (h.valid ⟨a,b⟩) (next.west far) east).1

end Spool

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
