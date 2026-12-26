module

public import Gacs.Paper.Gap15.ClockDoomAdvance
public import Gacs.Paper.Gap15.ClockMarkPrior

/-! G · §16.4 → §20.2. A unanimously retiring row starts entirely above the permission threshold. -/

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


def horizon (s : Level) (t : Time) := expiry s (splitEnd s t)
theorem full_price (s : Level) (t : Time) : splitEnd s t ≤ horizon s t :=
  le_self_add.trans le_self_add

structure Walk (j : Stage p e) (home : ℤ) (a b c stop : Time) (k : ℕ) : Prop where
  room : Lift21.wideEnough ≤ j.s.plan.R
  start : j.RimStrip home a b k
  mature : a+2817*j.s.high < b
  high : ¬j.belowAt home k b
  dry : j.rimClear home a c
  cover : ∀ t ∈ Set.Icc b c, supportedAt j home t
  last : stop ≤ c
  finish : expiry j.s stop ≤ c ∨ settled j.r j.h home c
  retiring : ∀ i < j.s.Q, (stateRow j.r j.h home b i).doomed = true

def intact (j : Stage p e) (o : ℤ) (v : Time) :=
  members j.r j.h o v ∧ ∀ n < j.s.Q, ripe (stateRow j.r j.h o v n)

variable {home : ℤ} {c stop : Time}
namespace Walk
variable (r₀ : Walk j home a b c stop k)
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

end Walk
end Doom


end Stage

end
end Gacs.Paper.Frontier
