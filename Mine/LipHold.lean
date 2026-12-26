module

public import Mine.LipCount
public import Gacs.Paper.Frontier.Count

/-! §17.2. The countdown in time. A young member column loses at most one count per lower dwell, so a
member with one count left had at most 65 left at every date in the last 42 and a half upper dwells. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal Control
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {a t w : Time}

/-- One call of a member takes off at most one count, at any age. -/
theorem LipCount.step {s : Level} {i : Ten.Input (Control.S s)} {z : Control.D s}
    (step : Control.Follows i z) (here : i.center.2.kind = .member) (now : z.kind = .member) :
    i.center.2.marchWait.val ≤ z.marchWait.val+1 := by
  have old : i.center.2.kind.live := by rw [here]; trivial
  have live : z.kind.live := by rw [now]; trivial
  have stay : Control.continuing i (Control.change i) := ⟨old,step.kind ▸ live⟩
  obtain ⟨w,rfl⟩ := step.on live.1
  rw [put_march]
  change i.center.2.marchWait.val ≤ (if Control.continuing i (Control.change i) then
    if Control.ending i then loaded p₁ else Control.marchClock i
    else Control.startMarch (Control.change i).kind).val+1
  have top : (loaded p₁).val = 132 := rfl
  have full : p₁ = 132 := rfl
  have lt := i.center.2.marchWait.isLt
  rw [ite_eq_left stay,Control.march_member i here]
  split_ifs with last paid
  · omega
  · generalize i.center.2.marchWait = w
    simp only [waitStep]
    split_ifs <;> simp <;> omega
  rw [Control.movement,Control.marchStep_eq]
  exact next_pause (Control.cells i) i.center.2.marchWait

/-- Over [a,t] a young member column loses n counts only by paying n lower dwells, less one. -/
theorem count_paid (run : MemberRun j.A x a t)
    (young : ∀ w ∈ Set.Icc a t, (j.A.F (j.h x w)).age.val < j.s.U-1) :
    ∃ n : ℕ, a+(n:Time)*j.M.P.lower ≤ t+j.M.P.lower ∧
      (j.data x a).marchWait.val ≤ (j.data x t).marchWait.val+n := by
  have main : j.fundedAt x a t (fun n z => z.kind = .member ∧ z.repair.age.val < j.s.U-1 ∧
      (j.data x a).marchWait.val ≤ z.marchWait.val+n) := by
    refine pay_calls _ run.first (fun u l h => run.tests u ⟨l.le,h⟩)
      ⟨run.live a ⟨le_rfl,run.first⟩,young a ⟨le_rfl,run.first⟩,by omega⟩
      (fun _ _ q => q.1.trans_ne (by decide)) ?_
    rintro b ab bt _ u _ _ _ follow n _ ⟨m,_,c⟩
    have date : b ∈ Set.Icc a t := ⟨ab.le,bt⟩
    have mem : (j.data x b).kind = .member := run.live b date
    have one := LipCount.step follow m mem
    refine ⟨mem,young b date,?_⟩
    change (j.data x u).marchWait.val ≤ _ at one
    omega
  obtain ⟨n,cost,⟨_,_,c⟩,_⟩ := main
  exact ⟨n,cost,c⟩

/-- With one count left, at most 65 were left at every date in the last 42 and a half upper dwells. -/
theorem low_since (run : MemberRun j.A x a t)
    (young : ∀ w ∈ Set.Icc a t, (j.A.F (j.h x w)).age.val < j.s.U-1)
    (short : 2*t ≤ 2*a+85*j.s.high) (last : (j.data x t).marchWait.val ≤ 1) :
    (j.data x a).marchWait.val ≤ 65 := by
  obtain ⟨n,cost,c⟩ := count_paid run young
  suffices n ≤ 64 by omega
  by_contra! big
  have h : 2*j.M.P.upper ≤ 3*j.M.P.lower := (limits j.s).2.2.2.2
  have r := mul_le_mul_of_nonneg_right (show (65:Time) ≤ n by exact_mod_cast big)
    (zero_le : 0 ≤ j.M.P.lower)
  have pos := j.M.P.pos
  change 2*t ≤ 2*a+85*j.M.P.upper at short
  rw [←NNReal.coe_lt_coe] at pos
  rw [←NNReal.coe_le_coe] at h short r cost
  push_cast at pos h short r cost
  linarith
end
end Gacs.Paper.Frontier.Stage
#print axioms Gacs.Paper.Frontier.Stage.low_since
