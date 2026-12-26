module

public import Gacs.Paper.Frontier.ReceiptCoilLocal

/-! §18.1. Permission of overlapping observations survives every concurrent commit. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Twelve
open Gacs.Paper.Uniform.Live.Mail.Drain
namespace Coil
open Spool.Mark ClearLine
set_option maxRecDepth 3200
set_option maxHeartbeats 700000
variable {d q i : ℤ} {x y : Lane} {r : ℤ → Mark} {z : Mark}

def applyRow (d q : ℤ) (r : ℤ → Mark) (y : Lane) := fun i => update d q i (r i) (y i)

theorem same (d q i : ℤ) (m : Mark) (e : Spool.cell m = y i) : applyRow d q (fun _ => m) y i = m := by
  unfold applyRow
  rw [←e]
  cases m <;> rfl

variable (h : Chart d q x r)
   (paid : ∀ i, inside d q i → Writes d q i r (applyRow d q r y i))
include h paid

theorem Chart.apply (legal : scopedRow q y) (floor : ∀ ⦃j p⦄, y j = some p → d ≤ p.home) : Chart d q y (applyRow d q r y) := by
  refine ⟨⟨fun i a b => (paid i ⟨a,b⟩).valid,?_⟩,?_,legal,floor,h.size,h.start⟩
  · intro i a b
    have west := (paid i ⟨a,by omega⟩).west b
    have east := (paid (i+1) ⟨by omega,by omega⟩).east (by omega)
    rw [add_sub_cancel_right] at east
    exact (commute h.size b (h.valid ⟨a,by omega⟩) west east).1.2.1
  intro i _
  unfold applyRow
  cases y i <;> cases r i <;> rfl

theorem Chart.remains (on : inside d q i) (unchanged : y i = x i)
    (next : Writes d q i r z) : Writes d q i (applyRow d q r y) z := by
  have frozen : applyRow d q r y i = r i :=
    same d q i (r i) ((h.exactAt i on).trans unchanged.symm)
  obtain ⟨a,b⟩ := on
  refine ⟨next.valid,?_,?_⟩
  · intro pos
    rw [frozen]
    have west := (paid (i-1) ⟨by omega,by omega⟩).west (by omega)
    rw [sub_add_cancel] at west
    exact (commute h.size (by omega) (h.valid ⟨by omega,by omega⟩) west (next.east pos)).2
  intro far
  rw [frozen]
  have east := (paid (i+1) ⟨by omega,by omega⟩).east (by omega)
  rw [add_sub_cancel_right] at east
  exact (commute h.size far (h.valid ⟨a,b⟩) (next.west far) east).1

end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
