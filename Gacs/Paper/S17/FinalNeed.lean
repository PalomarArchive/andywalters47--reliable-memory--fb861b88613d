module

public import Gacs.Paper.S17.FinalDivision

/-! §17.2 → §20.2. Reduce the meeting to the actual simultaneous clocks of the single final break. -/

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

/-- If this actual recovery missed its deadline, the row
must contain a unique, uninterrupted break lasting at least
2772 upper dwells after all grant fronts have filled. -/
theorem final_break (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
    (shape : e.Rising r v b)
    (held : e.planted r a (v+51458*j.s.high))
    (empty : ∀ n, r.L ≤ n → n < r.R →
      ¬member j.A (Seventeen.baseAt j.A e.y n) (v+51190*j.s.high))
    (miss : ¬e.lit v) :
    let u := v+45490*j.s.high
    let c := purged j.A u
    let d := rounds j.A c r.length
    let t := settledAt j.A u r
    let z := j.warmEnd u r
    e.planted r a z ∧ Chain.Frame j e.y r c z ∧
      Crossing j.A j.issuer j.portal e.y r c z ∧
      ∃ k, seamAt j.A e.y r c t k ∧ Chain.Divided j e.y r d t z k := by
  let u := v+45490*j.s.high
  have l : 0 < r.L := lt_of_lt_of_le (by decide) shape.L
  have h : r.R < j.s.Q := by have := shape.R;omega
  obtain ⟨short,last⟩ := q.middle_dates l h
  have start : purged j.A u = v+51190*j.s.high := by
    change v+45490*j.s.high+5700*j.s.high = _
    ring
  rw [←start] at empty
  rw [show v+51458*j.s.high = purged j.A u+268*j.s.high by rw [start];ring] at held
  have edge := q.paid_lips f init big shape le_rfl short last held empty
  have seen := q.held_by_edge f shape short last edge
  have front := q.swept_empty f init big shape le_rfl short last seen empty
  have frame := q.after_clear f init big shape le_rfl short last seen empty
  have g := frame.ready _ ⟨le_self_add.trans front.duration,le_rfl⟩ (frame.held f)
  refine ⟨seen,frame,front,?_⟩
  by_contra no
  apply miss
  apply q.crossed_lit f init big l h shape.cover le_rfl last short seen front
  intro o k around cut _ _ old
  have split : seamAt j.A e.y r (purged j.A u) (settledAt j.A u r) k :=
    ⟨cut.1,around.low.trans cut.2.1,cut.2.2.1.trans_le around.high,cut.2.2.2⟩
  have lag : settledAt j.A u r + 2*j.s.high ≤ j.warmEnd u r :=
    add_le_add_right ((mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 170)
      (zero_le : 0 ≤ j.s.high)).trans le_add_self) _
  exact False.elim (no ⟨k,split,g.divided f frame.lips front shape.gap rfl lag split old⟩)
end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier

