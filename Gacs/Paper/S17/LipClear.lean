module

public import Gacs.Paper.S17.LipMeter
public import Gacs.Paper.S17.ApertureLayer

/-! §17.2. All later deaths of the surviving lips are excluded by the actual physical clocks. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}
namespace RecoveryWindow.Urgent
variable {e : j.RecoveryWindow} (q : e.Urgent i v a b) {r : Rims j.s}
include q

/-- Any mark still threatening an exposed, protected lip
after 267 upper dwells requires a prior unexposed inward
contact. In a freshly empty strip that contact would still
be present. No clean phase at the boundary is assumed. -/
theorem lip_clear {u : Time} {dir : Bool} (f : funded j.s)
    (shape : e.Rising r v b) (edge : mouth (j:=j) r k dir)
    (start : b ≤ u) (time : u+j.s.high+266*j.s.high ≤ t)
    (finish : t ≤ e.v) (short : t ≤ b+100000*j.s.high)
    (seen : e.planted r a t) (frame : Chain.Frame j e.y r u t)
    (lost : ¬paired (Control.cells (j.readControl (Nineteen.place j.s e.y k) t)) dir) :
    j.flagged (Nineteen.place j.s e.y k) t = false := by
  let y := Nineteen.place j.s e.y k
  have ext := edge.protected.1
  have clean := (shape.cover _ ext.1 ext.2).2.1
  have ab := (q.live ext.1 clean).first
  have au := ab.trans start
  have ut : u ≤ t := le_self_add.trans (le_self_add.trans time)
  have col := q.standing shape.cover ext ⟨au.trans ut,finish⟩ seen
  have g := frame.ready _ ⟨ut,le_rfl⟩ (frame.held f)
  have history {w : Time} (l : w ≤ t) : e.planted r a w :=
    fun i c z d => seen i c z ⟨d.1,d.2.trans l⟩
  have along (w : Time) (d : w ∈ Set.Icc u t) :
      anyExposed (Control.read (j.readControl y w)) := by
    by_contra sheltered
    have link := q.ridge_pair f shape.cover edge ⟨au.trans d.1,d.2.trans finish⟩
      (history d.2) sheltered
    exact lost (g.lip_lock f frame.lips edge shape.gap d.1 d.2 link.1)
  have credit : 300006 ≤ j.markLeft y u := by
    have init : j.markLeft y b = markDelay := by
      change reloadCost (j.fields.delay (j.h (Nineteen.place j.s e.y k) b)) = _
      rw [(e.pre_reset q.land q.prefixRow shape.late edge.protected.2.1 ⟨ab,le_rfl⟩).2.2]
      rfl
    have pay := j.mark_credit (col.during ab start ut) (ut.trans short)
    change j.markLeft y b ≤ j.markLeft y u + _ at pay
    rw [init,markDelay] at pay
    omega
  by_contra! hot
  obtain ⟨w,d,_,bad|⟨mark,bad⟩⟩ := marked_while_exposed (col.during au ut le_rfl)
    time (short.trans (add_le_add_left start _)) credit along (Bool.eq_true_of_not_eq_false hot)
  · have low := q.ridge_zero shape.cover ext ⟨au.trans d.1,d.2.trans finish⟩
      (history d.2) shape.late edge.protected.2.1
    change (j.fields.repair (j.h (Nineteen.place j.s e.y k) w)).healing.val = healSpan at bad
    rw [low] at bad
    exact (by revert bad;decide)
  have age := q.ridge_dry shape.cover ext ⟨au.trans d.1,d.2.trans finish⟩
    (d.2.trans short) (history d.2) mark
  change j.s.U-2*j.s.Q < (stateRow j.r j.h e.y w k).age.val at bad
  omega
end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
