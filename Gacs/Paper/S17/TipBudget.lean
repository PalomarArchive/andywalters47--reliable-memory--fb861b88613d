module

public import Gacs.Paper.S17.TipTrace
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! §17.2. Price every outward installation by height in the opening. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

/-- Eligibility on the first surviving shoulder. The only
unpriced command here is an age change already pending at
Purge itself. It must commit within one upper dwell. -/
def shoulderBudget (j : Stage p d) (x : ℤ) (r : Bool) (a b : Time) (m : ℕ) :=
  ∀ k < j.s.Q, member j.A (Seventeen.baseAt j.A x k) a →
    j.outwardClear x r k a → ∀ w ∈ Set.Icc a b, w < a+j.s.high →
    (stateRow j.r j.h x w k).age.on ≤ m

/-- Number of potentially missing pitches toward the
inside of the initial gap. -/
def tipDepth {s : Level} (q : Rims s) (r : Bool) (k : ℕ) :=
  if r then min (k+1) q.R-q.L else q.R-max k q.L

variable {r : Bool} {q : Rims j.s}

/-- Each first occupation is charged to its actual generation.
All earlier donors are reached while the outward neighbor is
still absent. The charge overestimates every individual life
by the full crossing time, so no simultaneous calls are needed. -/
theorem tip_budget (f : funded j.s) (safe : j.watchedRow x a b)
    (ret : Retained j.A x a b) (limit : b ≤ a+100010*j.s.high)
    (known : ∀ k < j.s.Q, k < q.L ∨ q.R ≤ k → member j.A (Seventeen.baseAt j.A x k) a)
    (small : ∀ k, q.L ≤ k → k < q.R → Seventeen.young j.A (Seventeen.baseAt j.A x k) a b)
    (prior : j.shoulderBudget x r a b m)
    (on : k < j.s.Q) (at' : a ≤ t) (tb : t ≤ b)
    (now : member j.A (Seventeen.baseAt j.A x k) t)
    (clear : j.outwardClear x r k t) (n : ℕ) (bound : tipDepth q r k ≤ n) :
    (stateRow j.r j.h x t k).age.on < m+(n+1)*160000 := by
  induction n using Nat.strong_induction_on generalizing k t with
  | ind n ih =>
    by_cases start : member j.A (Seventeen.baseAt j.A x k) a
    · have paid := prior k on start (clear.before ret tb a ⟨le_rfl,at'⟩)
      have warm : a < a+j.s.high := lt_add_of_pos_right _
        (j.M.P.pos.trans_le j.M.P.ordered)
      have z := flank_run on safe.checks ret le_rfl at' tb limit start
        (fun w g => clear.before ret tb w ⟨g.1,g.2.le⟩) (paid a ⟨le_rfl,at'.trans tb⟩ warm)
        (fun _ u e => paid u ⟨e.1,e.2.trans tb⟩)
      omega
    have gap : q.L ≤ k ∧ k < q.R := by
      have out : ¬(k < q.L ∨ q.R ≤ k) := fun e => start (known k on e)
      omega
    obtain ⟨v,vt,rise⟩ := member_entry at' start now
    obtain ⟨l,h,_,next,u,au,uv,root,openAt,old⟩ :=
      inward_grant f safe ret on clear tb rise vt (small k gap.1 gap.2)
    have depth : tipDepth q r l < n := by
      unfold tipDepth at *
      cases r <;> simp only [Bool.false_eq_true,ite_false,ite_true] at bound next ⊢ <;> omega
    have earlier := ih _ depth h au (uv.le.trans (vt.trans tb)) root openAt le_rfl
    have price := flank_run on safe.checks ret rise.later.le vt tb limit rise.new
      (fun w g => clear.before ret tb w ⟨rise.later.le.trans g.1,g.2.le⟩)
      (m:=m+n*160000) (by rw [old]; omega)
      (fun no => False.elim (no rise.change))
    omega

end Stage

end
end Gacs.Paper.Frontier
