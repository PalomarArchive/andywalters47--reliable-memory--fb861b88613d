module

public import Gacs.Paper.Frontier.DuetRestGoal

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}

open Fifteen Gap15
namespace Doom

open Seventeen.Locus
variable {j}



/-- ClockDoomWalk stopped when the available rim expires. A potential
loss is charged to Resting here instead of an assumed last settlement. -/
structure ToRest (j : Stage p e) (home : ℤ) (a b c stop : Time) (k : ℕ) : Prop where
  room : Lift21.wideEnough ≤ j.s.plan.R
  start : j.RimStrip home a b k
  mature : a+2817*j.s.high < b
  high : ¬j.belowAt home k b
  dry : j.rimClear home a c
  cover : ∀ t ∈ Set.Icc b c, supportedAt j home t
  last : stop ≤ c
  missing : ¬ ∃ v, Resting j home b c v
  retiring : ∀ i < j.s.Q, (stateRow j.r j.h home b i).doomed = true

variable {home : ℤ} {c stop : Time}
namespace ToRest
variable (r₀ : ToRest j home a b c stop k)
include r₀

theorem warm : a+2*j.s.high ≤ b :=
  (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 2817)
    zero_le)).trans r₀.mature.le

theorem before : a ≤ b := le_self_add.trans r₀.warm

theorem base : intact j home b := by
  have row := r₀.start.rows b ⟨r₀.before,le_rfl⟩
  refine ⟨row,fun n on => ⟨?_,r₀.retiring n on⟩⟩
  have i := Nat.lt_of_succ_lt r₀.start.inside.2
  have move := pitch_distance (n:=j.s.Q-1) row.2.1 on k i (by omega) (by omega)
  have h := r₀.high
  have age : 4*j.s.Q ≤ j.s.U := le_add_self
  unfold belowAt at h
  change j.s.U-2*j.s.Q < (stateRow j.r j.h home b n).age.val
  omega

theorem safe : j.pitchGuard home a stop := by
  intro i l t d
  rcases le_total t b with h|h
  · exact r₀.start.safe i l _ ⟨d.1,h⟩
  have before : a+j.s.high < b :=
    lt_of_le_of_lt (add_le_add le_rfl (by
      have h := mul_le_mul_of_nonneg_right (by norm_num : (1:Time) ≤ 2817)
        (zero_le : 0 ≤ j.s.high)
      rwa [one_mul] at h)) r₀.mature
  exact r₀.dry _ (j.rim_self l) _ (before.trans_le h) (d.2.trans r₀.last)

theorem cold (date : t ∈ Set.Icc b stop)
    (old : ∀ w ∈ Set.Icc b t, intact j home w) : coldRow j home t := by
  have rows : ∀ w ∈ Set.Icc a t, members j.r j.h home w := by
    intro w h
    rcases le_total w b with k|k
    · exact r₀.start.rows _ ⟨h.1,k⟩
    exact (old _ ⟨k,h.2⟩).1
  have clean : j.rimClear home a t :=
    fun y m v l h => r₀.dry y m v l (h.trans (date.2.trans r₀.last))
  refine coldRow.of_rows (r₀.mature.trans_le date.1) rows clean ?_ ?_
  swap
  · intro u ut near n on
    rcases le_total b u with bu|ub
    · exact ((old u ⟨bu,ut⟩).2 n on).2
    exact r₀.start.marked r₀.mature (fun n on => ⟨(r₀.base.2 n on).2,(r₀.base.2 n on).1⟩) ub
      (date.1.trans_lt near) on
  intro y g
  obtain ⟨i,on,rfl⟩ := aligned g
  exact j.thawed_rim clean (fun n k z d => r₀.safe n k z ⟨d.1,d.2.trans date.2⟩)
    (fun _ h => (rows _ h).cohort) (r₀.mature.trans_le date.1) le_rfl (j.rim_self on)
    (j.row_resident (old _ ⟨date.1,le_rfl⟩).1 on)

theorem early (date : t ∈ Set.Icc b stop)
    (old : ∀ w ∈ Set.Icc b t, intact j home w) (on : n < j.s.Q) :
    (stateRow j.r j.h home t n).age.val ≠ j.s.U-1 := by
  intro terminal
  have now := old _ ⟨date.1,le_rfl⟩
  have guard := r₀.cold date old

  have shutAll : closedRow j home (atTime j.h t) := by
    intro x d m
    have h : belonging j.A home x t := ⟨d,m⟩
    obtain ⟨i,l,rfl⟩ := aligned h
    refine ⟨(now.2 i l).1,(now.2 i l).2,fun mid => ⟨?_,guard.1 _ h⟩⟩
    change (stateRow j.r j.h home t i).addr.val = center j.s at mid
    rw [raw h,center] at mid
    have eq : i = j.s.Q/2 := by omega
    subst i
    have age := crest now.1 on
    have own_lt : (stateRow j.r j.h home t (j.s.Q/2)).age.val < j.s.U :=
      (stateRow j.r j.h home t (j.s.Q/2)).age.isLt
    change (stateRow j.r j.h home t (j.s.Q/2)).age.val = j.s.U-1
    omega
  have deep := lt_of_le_of_lt
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 2817) zero_le))
    (r₀.mature.trans_le date.1)
  have last := date.2.trans r₀.last
  rcases le_total (expiry j.s t) c with full|soon
  · exact incompatible home r₀.start.fund r₀.dry deep last
      (fun h => r₀.cover _ ⟨(date.1.trans le_self_add).trans le_self_add,h⟩)
      (fun h => (h.not_ge full).elim) now.1 shutAll guard
  obtain ⟨span,_⟩ := watch r₀.start.fund r₀.dry deep le_rfl soon now.1 shutAll guard
  exact r₀.missing ⟨t,⟨date.1,last⟩,soon,now.1,guard,
    fun _ d _ _ here => span.holds d _ here.1 here.2⟩

end ToRest

end Doom
end Stage
end
end Gacs.Paper.Frontier

