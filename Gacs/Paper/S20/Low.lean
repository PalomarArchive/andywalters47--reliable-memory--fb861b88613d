module

public import Gacs.Paper.S20.Finish
public import Gacs.Paper.S15.Duration
public import Gacs.Paper.S15.Charge

/-! Consumer F, 20.2(3) feeds the lower
dwell test in E. Leave the trace and
exceptional timer charges to G. Both
are on the actual lower history. -/

@[expose] public section

namespace Gacs.Paper.Twenty

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen
open scoped Classical ENNReal
noncomputable section

open Fifteen

variable {s : Level} {L A : Layer} (r : Reader s L A) (h : History ℤ L.S)

/-- A missed-link allowance and partial
March timer fit beside the 2Q end loss.
At least half of RQ is left for excess. -/
theorem early (s : Level) {d : ℕ} (k : 2*d ≤ s.plan.R*s.Q) :
    loFactor s.plan.R s.n + (delta+1) + p₁*(2*s.Q+1) + d ≤ p₁*s.U := by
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

structure Controls where
  actor : L.S → Fourteen.Actor s
  observed : ∀ i, (actor i).toCell = r.state i
  wait : L.S → Counter p₁
  call : Ten.Input (Fourteen.Actor s) → Bool → Kind → Prop

variable (c : Controls r) (M : Ten.Rob L.S L.D)

def scene : Scene s L.S L.D := ⟨M,h,c.actor,c.call⟩

structure Fast (u v : Time) where
  p : Event
  q : Event
  ps : List Event
  first : u ≤ p.t
  last : q.t ≤ v
  cost : TraceBudget (scene r h c M) p ps q
  paid : Chain (charged (scene r h c M)) p ps q
  stayed : Chain (fun i j => ¬transfers (scene r h c M) i j) p ps q
  age : (s.U:ℤ) ≤ ageProgress (scene r h c M) p ps + 2*s.Q
  excess : 2*extra (scene r h c M) c.wait p ps ≤ s.plan.R*s.Q

/-- Every eligible work-period trace
with no transfers pays the full lower
period at the next level. -/
theorem lower_period (m : M.P.lower = s.low) {u v : Time} (k : Fast r h c M u v) :
    u+s.next.low ≤ v := by
  have d := partial_cost (scene r h c M) c.wait k.cost.1
  have a := k.age
  have l := early s k.excess
  have e : loFactor s.plan.R s.n ≤ k.ps.length-(delta+1) := by
    norm_num [p₁,p₀] at d l
    omega
  have f := full_time _ k.cost k.paid k.stayed
  simp only [scene,m] at f
  refine le_trans (add_le_add k.first ?_) (f.trans k.last)
  change (↑(lower s.plan.R (s.n+1)):Time) ≤ _
  rw [lower,mul_comm (lower s.plan.R s.n),Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr e) zero_le

end
end Gacs.Paper.Twenty
