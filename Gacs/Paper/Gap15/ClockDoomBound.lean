module

public import Gacs.Paper.Gap15.ClockDoomWalk

/-! G · §16.4 → §20.2. Terminal age at any pitch would force central loss and exhaust the upper decoder. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}

open Fifteen Gap15
namespace Doom

open Seventeen.Locus
variable {j}

variable {home : ℤ} {c stop : Time}
namespace Walk
variable (r₀ : Walk j home a b c stop k)
include r₀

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
  have last : expiry j.s t ≤ expiry j.s stop :=
    add_le_add_left (add_le_add_left date.2 _) _
  refine incompatible home r₀.start.fund r₀.dry (lt_of_le_of_lt
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 2817) zero_le))
    (r₀.mature.trans_le date.1))
    (date.2.trans r₀.last)
    (fun h => r₀.cover _ ⟨(date.1.trans le_self_add).trans le_self_add,h⟩) ?_ now.1 ?_ guard
  · exact fun h => r₀.finish.resolve_left (fun long => h.not_ge (last.trans long))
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

end Walk
end Doom


end Stage

end
end Gacs.Paper.Frontier
