module

public import Gacs.Paper.S17.Relight.GuardSide
public import Gacs.Paper.S17.FenceFloor
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! §17.2. Supply the physical fence from a centered lower-clock incident. No exposed member is assumed retained through Purge. -/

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

/-- Before the first admissible depth window, a nonempty
outer seat in the corridor must have the original index. -/
theorem fresh (f : funded j.s) (left : 45 ≤ r.L) (right : r.R+45 ≤ j.s.Q)
    (cover : e.contained r)
    (loc : Seventeen.around j.A (e.opening r) 45 x) (outside : x ∉ e.opening r)
    (time : t ∈ Set.Icc (v+22*j.s.high) (v+67*j.s.high)) : ¬stray j.A e.y x t := by
  intro wrong
  obtain ⟨k,on,away,l,h⟩ := align_floor (near_inside left right loc) outside
  have old := q.holdsOutside on (cover _ on away).2.1
  have early : a ≤ t := le_self_add.trans
    (q.land.near.le.trans (q.land.drySide.le.trans (le_self_add.trans time.1)))
  have held := old.until early (time.2.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _))
  have live : (j.A.F (j.A.h (Nineteen.place j.s e.y k) t)).kind.live := by
    rw [show (j.A.F _).kind = .member from held.live t ⟨early,le_rfl⟩];trivial
  have room := j.ground.regular.legal t _ _ (j.ground.letters _ live).1
    (j.ground.letters _ wrong.1).1
  dsimp only at room
  change x < Nineteen.place j.s e.y k+j.A.M.B at h
  have eq : x = Nineteen.place j.s e.y k := by omega
  subst x
  have name := q.still_at f on held
  apply wrong.2
  change e.y+(k:ℤ)*j.s.B -
    ((j.markAt (Nineteen.place j.s e.y k) t).addr.val % (j.s.Q:ℤ))*j.s.B = e.y
  rw [name,Int.emod_eq_of_lt (by omega) (by omega),add_sub_cancel_right]

/-- One measured strike supplies every field of the corridor
record when it is at least 45 pitches from both ends. -/
def fence (f : funded j.s) (left : 45 ≤ r.L) (right : r.R+45 ≤ j.s.Q)
    (cover : e.contained r) :
    Fence j.fields (e.opening r) e.y 45 (v+20*j.s.high)
      (v+22*j.s.high) (v+60000000*j.s.high) := by
  let l := Nineteen.place j.s e.y r.L
  let h := Nineteen.place j.s e.y r.R
  have hi : h ≤ e.y+(j.s.Q:ℤ)*j.M.B :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast r.inside) (by positivity)) _
  have small : h ≤ l+(delta:ℤ)*j.M.B := by
    have narrow := r.middle (by omega) (by omega)
    unfold h l Nineteen.place
    rw [show j.s.B=j.M.B from rfl,add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by omega) (by positivity)) _
  have inspect (x : ℤ) (loc : Seventeen.around j.A (e.opening r) 45 x) :=
    q.search_area (l:=e.y) (h:=e.y+(j.s.Q:ℤ)*j.M.B) le_rfl le_rfl (x:=x) (by
      have p := near_inside left right loc
      rw [Set.mem_Ico] at p ⊢
      omega)
  refine ⟨q.scanner f (l:=l) (le_add_of_nonneg_right (by positivity)) hi small,
    j.clearClock,?_,by decide,?_,?_,fun x loc => (inspect x loc).1,
    fun x loc => (inspect x loc).2,?_⟩
  · change v+20*j.s.high+j.s.high < v+22*j.s.high
    rw [add_assoc,←add_one_mul]
    exact add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num)
      (j.M.P.pos.trans_le j.M.P.ordered)) _
  · refine add_le_add le_self_add ?_
    unfold Locus.reachSpan
    have bound := q.core.size
    exact mul_le_mul_of_nonneg_right (by
      have s₀ : (6:Time) ≤ j.s.Q := by exact_mod_cast (show 6 ≤ j.s.Q by omega)
      exact le_trans (by norm_num : (60000000:Time) ≤ 10000000*6)
        (mul_le_mul_of_nonneg_left s₀ (by norm_num))) zero_le
  · exact add_le_add le_self_add (mul_le_mul_of_nonneg_right (by norm_num) zero_le)
  intro x loc out t time _
  apply q.fresh f left right cover loc out
  change t ∈ Set.Icc _ (v+22*j.s.high+45*j.s.high) at time
  rwa [add_assoc,←add_mul,show (22:Time)+45 = 67 by norm_num] at time
end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
