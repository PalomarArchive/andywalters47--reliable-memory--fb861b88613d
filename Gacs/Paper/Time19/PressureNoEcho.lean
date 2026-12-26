module

public import Gacs.Paper.Time19.PressureTapCostAge

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)
variable {g : Goal} {e : Round g}
variable {c : ℤ} {i k : Address e.j.s} {b q t u : Time} {r : Bool}

theorem noEcho : NoEcho := by
  intro seed g e c t cap clear h pairs echo
  obtain ⟨f,pay⟩ := h
  have book := uniformRecord seed g e c t cap clear f pay
  obtain ⟨i,a,b,tri,hi⟩ := changes echo
  obtain ⟨k,x,y,z,mid,old,zt,price⟩ := backTriple seed g e c t cap clear pairs i a b tri
  obtain ⟨u,uz,tap,base,cost⟩ := twoTaps seed g e c z (zt.trans cap) (clear.earlier zt)
    k mid x y old
  have span : t ≤ x+((drift e.j.s i + 1:ℕ):Time)*(25*e.j.s.high) := by
    apply hi.le.trans
    apply (add_le_add_left price _).trans
    push_cast
    rw [add_assoc]
    exact add_le_add_right (by
      rw [show (drift e.j.s i:Time)*(2*e.j.s.high)+6*e.j.s.high =
             ((drift e.j.s i:Time)*2+6)*e.j.s.high by ring,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by rw [add_mul,one_mul];gcongr <;> norm_num)
        zero_le) _
  have xt := (old.ab.trans old.last).le.trans zt
  have short := spanMarch seed cap clear old.first xt _ span
  have floor := cost.trans (agesForward seed cap clear old.top zt)
  have reach := reachBound seed cap clear book pairs tri.top mid
  have pos : 0 < sizeAt e c k u := (tap.1.ready seed clear cap (uz.trans zt)).2.2.1
  have high : 400000000 * sizeAt e c k u ≤ e.j.s.plan.R * sizeAt e c k u :=
    Nat.mul_le_mul_right _ (huge g)
  rcases tap.cost seed cap clear book pairs mid (uz.trans zt) with same|spent <;> omega

theorem quiet : Quiet := by
  intro seed g e c b cap clear h
  suffices ∀ n : ℕ, ∀ t : Time, ⌊t⌋₊ = n → t ≤ b → pairedAt e c t ∧ ¬atypical e c t from
    this _ b rfl le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t date early
    have all : ∀ u ≤ t, pairedAt e c u := by
      intro u ut
      have up := ut.trans early
      refine pairBefore seed g e c u (up.trans cap) (clear.earlier up) ?_
      intro v older vu
      exact (ih _ ((older.trans_le (Nat.floor_mono ut)).trans_eq date) v rfl (vu.trans up)).2
    have pair := all t le_rfl
    exact ⟨pair,not_or.mpr ⟨sameWidth seed g e c t (early.trans cap) (clear.earlier early)
      (h.before early) pair,noEcho seed g e c t (early.trans cap) (clear.earlier early)
      (h.before early) all⟩⟩

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
