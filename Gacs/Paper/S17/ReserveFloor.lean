module

public import Gacs.Paper.S17.ShoulderClock

/-! §16.4 → §20.2. Charge the one vertical clock before the danger zone for late doomed members. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

/-- The trace leaves at most one initial partial period and
has no excess. This permits keeping six Q of age in reserve,
including §17.2's last three Q of danger. -/
theorem price_margin (s : Level) :
    loFactor s.plan.R s.n + (delta+1) + p₁*(7*s.Q+1) ≤ p₁*s.U := by
  have room : 1000 ≤ s.plan.R := by
    refine le_trans ?_ s.plan.ample
    have u := s.plan.wide
    exact le_trans (by decide : 1000 ≤ 9^3*(9+1))
      (Nat.mul_le_mul (Nat.pow_le_pow_left u _) (Nat.add_le_add_right u _))
  have q := (stages s).1
  have g := Nat.mul_le_mul_right s.Q room
  have b := (period_factors s.plan.large s.n).1
  rw [Twelve.elapsed] at b
  change _ + s.plan.R*s.Q = _ at b
  norm_num [p₁,p₀,delta] at b ⊢
  omega

/-- A measured vertical run reaching the earlier six-Q threshold
has already paid the entire lower dwell of the simulated cell. -/
theorem duration_margin (run : MemberRun j.A x a b)
    (free : ∀ t ∈ Set.Ico a b, (j.A.F (j.h x t)).frozen.val = 0)
    (endAt : switch j.h x b)
    (low : (j.A.F (j.h x a)).age.val ≤ j.s.Q)
    (high : j.s.U ≤ (j.A.F (j.h x b)).age.val + 6*j.s.Q) :
    a+j.s.next.low ≤ b := by
  obtain ⟨ps,q⟩ := to_switch run free endAt
  obtain ⟨zero,amount⟩ := Tick.total q
  have cost : TraceBudget j.A ⟨x,a⟩ ps ⟨x,b⟩ :=
    ⟨Fifteen.weaken q (fun _ _ k => .inl (.inl k.upright)),(Tick.count q).1.trans (by omega)⟩
  have calendar := full_time j.A cost (Fifteen.weaken q (fun _ _ k => k.dwell))
    (Fifteen.weaken q (fun _ _ k => k.no_transfer))
  have spent := partial_cost j.A j.c.wait q
  rw [zero] at spent
  change ((j.A.F (j.h x b)).age.val:ℤ)-(j.A.F (j.h x a)).age.val ≤ _ at amount
  have enough : loFactor j.s.plan.R j.s.n ≤ ps.length-(delta+1) := by
    have margin := price_margin j.s
    norm_num [p₁,p₀] at spent margin
    omega
  refine le_trans (add_le_add_right ?_ a) calendar
  change (↑(Eleven.lower j.s.plan.R (j.s.n+1)):Time) ≤ _
  rw [Eleven.lower,mul_comm (Eleven.lower j.s.plan.R j.s.n),Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr enough) zero_le
end Stage

end
end Gacs.Paper.Frontier
