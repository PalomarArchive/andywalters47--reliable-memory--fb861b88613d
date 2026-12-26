module

public import Channel.Gap
public import Cont.Onepause

/-! §21.4. **No late cell stands in a short gap.** A late cell of the left arm of r shows that this arm is full. But it would lie over e. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {e r y : ℤ} {a N n : ℕ}

theorem Gap.no_shield (G : Gap j e r a N) (y0 : e+(j.s.Q:ℤ)*j.s.B ≤ y) (y1 : y < r) (late : Ext.clearN j ≤ n) (late' : 533*(j.s.Q*highN j.s) ≤ n)
    (nN : n ≤ N) : ¬shielded (j.data y (date a n)) := by
  intro sh
  have B0 : (0:ℤ) < j.s.B := by exact_mod_cast j.A.M.width
  have ap := G.apart
  have st := G.short
  obtain ⟨k,k0,kQ,am,raw,w⟩ := shielded_row sh
  obtain ⟨i,i0,iQ,yi,ad⟩ := G.arm_right y0 y1 late nN w
  have ra : rawAt j y (date a n) = ((j.data y (date a n)).repair.addr.val:ℤ) := rfl
  obtain rfl : i = k := by omega
  have ez : y-i*(j.s.B:ℤ) = r-(j.s.Q:ℤ)*j.s.B := by rw [yi]; unfold pt; ring
  rw [ez] at am
  obtain ⟨m,hm⟩ : ∃ m, m = n-533*(j.s.Q*highN j.s) := ⟨_,rfl⟩
  have em : m+533*(j.s.Q*highN j.s) = n := by omega
  have R : Rowsites j (r-(j.s.Q:ℤ)*j.s.B) (a+m) (533*(j.s.Q*highN j.s)) :=
    ((G.clean (r-(j.s.Q:ℤ)*j.s.B) (by linarith) (by linarith)).part (by omega)).rowsites
  have en : date (a+m) (533*(j.s.Q*highN j.s)) = date a n := by rw [SteadyBirth.date_shift,em]
  have e0 : date (a+m) 0 = date a m := by rw [SteadyBirth.date_shift,Nat.add_zero]
  rw [← en] at am sh
  rw [show y = pt j (r-(j.s.Q:ℤ)*j.s.B) i from yi] at sh
  refine (G.left m (by omega)).not_full (z := r-(j.s.Q:ℤ)*j.s.B) (by linarith) (by rw [abs_lt]; constructor <;> linarith) fun l l0 lQ => ?_
  rw [← e0]
  exact R.shield_full (Nat.mul_le_mul_right _ (by norm_num)) le_rfl am sh k0 kQ l0 lQ (by omega)

end
end Gacs.Paper.SteadyBirth
