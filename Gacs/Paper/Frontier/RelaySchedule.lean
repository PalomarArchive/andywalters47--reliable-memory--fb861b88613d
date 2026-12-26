module

public import Gacs.Paper.Frontier.RelayInstallGoal
public import Gacs.Paper.Uniform.LiveParityInputs

/-! Relate actual Compute ages to §19.3 adjacency demands. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Loading.Adj
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section
open Fourteen Fifteen Stage Stage.Ballot

open Live.Systematic

variable {s : Level} {r : Fin 3} {d : Bool} {t i k : ℕ}

def need (s : Level) (i k : ℕ) (d : Bool) : Need :=
  ⟨s,i,k,.adjacent d,true,.adjacency d,.adjArgument d⟩

theorem scheduled (fund : 400000000 ≤ s.plan.R) (i : ℕ)
    (lt : k < 347*s.Q) (atAge : t = slotStart s r d+k) :
    s.compute ≤ t ∧ t < s.process ∧
    (Live.Visit.mk s i 305).compute (Live.clock s t) =
      {pending := some (need s i k d)} := by
  let v : Live.Visit := ⟨s,i,305⟩
  let p := pre v r.val
  let z := if d then 4 else 2
  change t = Wave.origin s r + Eval.unit s + p + z*v.code+k at atAge
  have wide : k < v.code := lt
  have cost : 6*v.legalPeriod+5*v.code+6*s.Q ≤ Eval.unit s :=
    (v.phase (le_trans (show calendarFee 305 ≤ 400000000 by decide) fund)).1
  have ep : p ≤ 6*v.legalPeriod := by unfold p Systematic.pre; split <;> omega
  have ez : z ≤ 4 := by unfold z;split <;> decide
  have bound := Nat.mul_le_mul_right v.code ez
  have span : 4*Eval.unit s ≤ Eval.span s := by unfold Eval.unit;omega
  have lo : Wave.origin s r ≤ t := by omega
  have hi : t < Wave.origin s r + Eval.span s := by omega
  have val := Wave.active s v.addr r (t := Systematic.day v t)
    (by rw [Systematic.day,Wave.date_count]; exact lo)
    (by rw [Systematic.day,Wave.date_count]; exact hi)
  rw [Wave.offset,Systematic.day,Wave.date_count] at val
  obtain ⟨lu,hu,rem,div⟩ := val
  refine ⟨lu,hu,?_⟩
  have tick : (Live.clock s t).tick = t-Wave.origin s r := rem
  have rd : (Live.clock s t).round = r.val := div
  have un : (Live.clock s t).unit = Eval.unit s := rfl
  have computing : (Live.clock s t).computing = true := decide_eq_true ⟨lu,hu⟩
  change v.compute _ = _
  rw [Visit.compute,computing,rd,tick,un,ite_eq_right (by simp [r.isLt]),
    ite_eq_right (by omega),ite_eq_left (by omega),Visit.prepare]
  have prior : ¬ (r.val = 0 ∧ t-Wave.origin s r-Eval.unit s < 6*v.legalPeriod) := by
    rintro ⟨h,l⟩
    have e : p = 6*v.legalPeriod := ite_eq_left h
    omega
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,prior,ite_false]
  have sub : t-Wave.origin s r-Eval.unit s - p = k + z*v.code := by omega
  unfold p Systematic.pre at sub
  simp only [sub,Nat.add_mul_div_right _ _ (show 0 < v.code by omega),
    Nat.div_eq_of_lt wide,zero_add,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt wide]
  unfold z
  cases d <;> rfl

end
end Gacs.Paper.Frontier.WorkBand.Loading.Adj