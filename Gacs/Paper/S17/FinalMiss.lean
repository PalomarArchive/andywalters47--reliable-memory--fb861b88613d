module

public import Gacs.Paper.S17.FinalDrift

/-! §17.2. Translate a failed repair after last service to a long live dispute. -/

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

open Chain
/-- Only a true persistent missed clock comparison can
obstruct relighting after the grants enter an empty scar.
No prescribed switches or ideal pulse program is assumed. -/
theorem final_duel (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
    (shape : e.Rising r v b)
    (held : e.planted r a (v+51458*j.s.high))
    (empty : ∀ n, r.L ≤ n → n < r.R →
      ¬member j.A (Seventeen.baseAt j.A e.y n) (v+51190*j.s.high))
    (miss : ¬e.lit v) :
    let u := v+45490*j.s.high
    ∃ k, r.L ≤ k+1 ∧ k < r.R ∧
      Duel j e.y k (rounds j.A (purged j.A u) r.length) (j.observeAt u r) := by
  let u := v+45490*j.s.high
  let c := purged j.A u
  let d := rounds j.A c r.length
  have L := shape.L
  have R := shape.R
  obtain ⟨short,last⟩ := q.middle_dates (r:=r) (by omega) (by omega)
  obtain ⟨seen,frame,_,k,_,div⟩ := q.final_break f init big shape held empty miss
  have g := frame.ready _ ⟨le_self_add.trans (after_rounds.trans div.stop),le_rfl⟩ (frame.held f)
  have early : c ≤ d := le_self_add
  have after : b ≤ d := q.land.drySide.le.trans (le_self_add.trans (le_self_add.trans early))
  have ab : a ≤ d := (le_self_add.trans q.land.near.le).trans after
  have stop : j.observeAt u r ≤ j.warmEnd u r := le_self_add.trans observe_end.le
  have done : d ≤ j.observeAt u r := after_rounds.trans le_self_add
  have lift w (h : w ∈ Set.Icc d (j.observeAt u r)) : w ∈ Set.Icc d (j.warmEnd u r) :=
    ⟨h.1,h.2.trans stop⟩
  have small w (h : w ∈ Set.Icc d (j.observeAt u r)) n (on : n < j.s.Q) :
      (plate j e.y w n).age.on < j.s.U-1 := by
    by_cases ht : r.L ≤ n ∧ n < r.R
    · have up : (plate j e.y w n).age.on+2*j.s.Q < j.s.U :=
        (g.away ht.1 ht.2 f (early.trans h.1) (lift w h).2 (div.row w (lift w h) n on).1).2
      omega
    exact (seen n ⟨on,by omega⟩ w ⟨ab.trans h.1,(lift w h).2⟩).2
  have stop' := last.trans q.room.le
  have width := div.left
  have upper := div.right
  refine ⟨k,width,upper,by omega,by omega,?_,?_,?_,fun w h n on => (div.row w (lift w h) n on).2,
    small,fun w h => div.linked w (lift w h),fun w h => q.matched shape seen ab stop' div (lift w h),
    q.still_open f shape le_self_add short last seen frame div miss,
    fun w h => q.disputed_age shape seen stop' short div after (lift w h) (small w h)⟩
  · have size : r.length ≤ 21 := r.middle (by have := shape.L; omega) (by have := shape.R; omega)
    rw [observeAt,serviceTail,ite_eq_left size]
    change d+3119*j.s.high ≤ d+2772*j.s.high+(179*j.s.high+168*j.s.high)
    exact le_of_eq (by ring)
  · have := q.initial_age (t:=b) ⟨le_self_add.trans q.land.near.le,le_rfl⟩ (k:=k) (by omega)
    have := q.core.size
    omega
  · exact fun n on => ⟨j.ground,done,fun w h => (div.row w (lift w h) n on).1,
      fun w h => g.inspect.checks n on w ⟨early.trans h.1,(lift w h).2⟩⟩
end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier

