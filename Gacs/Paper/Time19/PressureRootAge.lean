module

public import Gacs.Paper.Time19.PressureRootRead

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

theorem recentRoot : RecentRoot := by
  intro p δ j x c i t start loc space
  suffices ∀ n : ℕ, ∀ v : Time, ⌊v⌋₊ = n → ∀ z : Address j.s,
      v ≤ byFinish p.plan j.n + 3*j.s.high → (col j c z.val v).kind = .germ →
      (col j c z.val v).core.val.addr = z →
        ((col j c z.val v).core.val.age.val:Time)*j.s.low ≤ 4*v from this _ t rfl i
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v date z paid live addr
    obtain ⟨q,older,delay,on,act⟩ := priorGerm start loc space paid live
    rcases germPrev on act live addr with fresh|⟨a,g,d,advanced⟩
    · rw [fresh,Nat.cast_zero,zero_mul]
      exact zero_le
    have back := ih _ (older.trans_eq date) q rfl a ((le_self_add.trans delay).trans paid) g d
    calc
      _ ≤ ((col j c a.val q).core.val.age.val+1:Time)*j.s.low :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast advanced) zero_le
      _ = ((col j c a.val q).core.val.age.val:Time)*j.s.low+j.s.low := by ring
      _ ≤ 4*q+j.s.low := add_le_add_left back _
      _ = 4*(q+j.s.low/4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left delay zero_le
end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
