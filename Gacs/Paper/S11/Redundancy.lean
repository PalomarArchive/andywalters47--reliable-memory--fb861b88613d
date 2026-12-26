module

public import Gacs.Paper.S11.Widths

/-! The redundancy inequality (11.12). The reciprocal
fraction R/(Qw) suggested by the proof on p.111 is the
larger of the two readings in #4049. Check both, using the
actual simultaneous complement allowance. -/

@[expose] public section

namespace Gacs.Paper.Eleven

open MeasureTheory
open scoped Classical ENNReal
noncomputable section

variable (f : Layout) (n : ℕ)

/-- Total capacity consists of P payload packets and
h packets for the other fields. -/
theorem split_cap : cap f n = (P f.R n + f.h) * portion f n := by
  rw [add_mul,(exact_portion f n).1]
  rfl

/-- The letter of a represented cell consumes less than
the colony's capacity by at least one upper payload packet. -/
theorem spare :
    cap f (n+1) + portion f (n+1) ≤ Q f.R n * cap f n := by
  have h : f.h + 1 ≤ f.a * f.h := by
    have := f.nonempty
    have := Nat.mul_le_mul_right f.h f.wide
    omega
  rw [split_cap,split_cap,(pack_eq f n).2]
  calc
    _ ≤ (f.a * P f.R n + f.a*f.h) * portion f (n+1) := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    _ = (P f.R n + f.h)*(f.a * portion f (n+1)) := by ring
    _ = _ := by rw [portion_scale]; ring

/-- One upper payload packet covers the larger of the
two proposed redundancy fractions of the parent state. -/
theorem covers_parent :
    f.R*P f.R (n+1)*cap f (n+1) ≤ Q f.R (n+1)*portion f (n+1) := by
  have h := f.narrow.trans (divides_colony f (n+1)).1
  have i : P f.R (n+1) + f.h ≤ f.R*(P f.R n + P f.R (n+1)) := by
    have t := Nat.mul_le_mul_right (P f.R n + P f.R (n+1)) f.large
    omega
  have d := (Nat.mul_le_mul_right (P f.R (n+1)) i).trans (packet_space f n)
  rw [split_cap,show Q f.R (n+1) = f.R * Q f.R n from pow_succ' _ _]
  convert Nat.mul_le_mul_right (portion f (n+1)) (Nat.mul_le_mul_left f.R d) using 1
  ring

/-- The integer form of (11.12) for δ=R/(Qw).
All factors are positive. -/
theorem capacity1112 :
    (Q f.R (n+1) + f.R * P f.R (n+1))*cap f (n+1) ≤
      Q f.R (n+1) * (Q f.R n*cap f n) := by
  rw [add_mul]
  apply le_trans _ (Nat.mul_le_mul_left _ (spare f n))
  rw [mul_add]
  exact Nat.add_le_add_left (covers_parent f n) _

/-- Equation (11.12) holds over the reals for both
the p.111 reading R/(Qw) and the p.109 expression Rw/Q. -/
theorem capacity_both :
    ∀ δ ∈ ({(f.R:ℝ)/(Q f.R (n+1)*width f.R (n+1)),
      (f.R:ℝ)*width f.R (n+1)/Q f.R (n+1)} : Set ℝ),
    cap f (n+1)*(1+δ) ≤ (Q f.R n:ℝ)*cap f n := by
  obtain ⟨_,r,p,q,_⟩ := lengths f (n+1)
  have e : (1:ℝ) ≤ (P f.R (n+1):ℝ)^2 := one_le_pow₀ (by exact_mod_cast p)
  have b : ((Q f.R (n+1):ℝ)+f.R*P f.R (n+1))*cap f (n+1) ≤
      (Q f.R (n+1):ℝ) * ((Q f.R n:ℝ)*cap f n) := by exact_mod_cast capacity1112 f n
  intro δ h
  have l : δ ≤ (f.R:ℝ)*P f.R (n+1)/Q f.R (n+1) := by
    rcases h with rfl|h
    · unfold width
      field_simp
      exact le_rfl
    · rw [Set.mem_singleton_iff] at h
      rw [h,width]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (div_le_iff₀ (by positivity)).mpr (by simpa [sq] using e)
  apply le_trans (b := (cap f (n+1):ℝ)*(1+(f.R:ℝ)*P f.R (n+1)/Q f.R (n+1)))
  · gcongr
  field_simp
  linarith

/-- For a budget of m separate bandwidth fields the
h-packet allowance suffices whenever 2m ≤ h. This counts
slots only, before laying out the individual fields. -/
theorem allocate {m : ℕ} (slots : 2*m ≤ f.h) :
    m * reserveBits f n ≤ complement f n := by
  apply (Nat.mul_le_mul_left _ (reserved f n).2).trans
  rw [← mul_assoc,mul_comm m]
  exact Nat.mul_le_mul_right _ slots

/-- At each of the three complement locations there is
room for the entire upper complement, even if half the
track is left for redundancy. Here 2h ≤ a is explicit. -/
theorem util_room (slots : 2*f.h ≤ f.a) :
    2 * complement f (n+1) ≤ Q f.R n * reserveBits f n := by
  rw [complement,← mul_assoc]
  exact (Nat.mul_le_mul_right _ slots).trans
    ((portion_scale f n).le.trans (Nat.mul_le_mul_left _ (reserved f n).1))

end
end Gacs.Paper.Eleven
