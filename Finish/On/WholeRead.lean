module

public import Gacs.Paper.S17.WholeRead
public import Finish.RowOn
public import Finish.On.WholeAge

/-! CLAUDE_1, 23 December 2026. WholeRead with the clocks read in the present window. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} (j : Stage p d)

def belowAtOn (x : ℤ) (i : ℕ) (v : Time) :=
    (stateRow j.r j.h x v i).age.on + j.s.Q < j.s.U

/-- On the first threatened row the preceding call still sees
a member in the commonOn period, so even a real end survives.
There is sufficient slack to rule out a terminal write too. -/
theorem whole_staysOn {i k : ℕ} (inside : 0 < i ∧ i+1 < j.s.Q) (on : k < j.s.Q)
    (warm : a+j.M.P.upper ≤ t) (safe : j.pitchGuard x a t)
    (seen : ∀ w ∈ Set.Ico a t, rowOn j.r j.h x w)
    (young : ∀ w ∈ Set.Ico a t, j.belowAtOn x i w) :
    (member j.A (Nineteen.place j.s x k) t ∧
      (stateRow j.r j.h x t k).age.on < j.s.U-1) ∧ serene (stateRow j.r j.h x t k) := by
  let y := Nineteen.place j.s x k
  have base := j.M.P.pos
  have first := (lt_add_of_pos_right a (base.trans_le j.M.P.ordered)).trans_le warm
  let P := fun z => ((j.A.F z).kind = .member ∧ (j.A.F z).age.on < j.s.U-1) ∧ serene (j.A.F z).toCell
  have priorGood (w : Time) (h : w ∈ Set.Ico a t) : P (j.h y w) :=
    ⟨⟨((seen w h).2.2 k on).2,
      lt_trans (Nat.lt_succ_self _) (whole_earlyOn (seen w h) inside on (young w h))⟩,
      ((seen w h).2.2 k on).1.2⟩
  by_cases prev : switch j.h y t
  case neg =>
    by_contra present
    obtain ⟨b,ab,bt,sw,absent,_⟩ := firstExit (x:=y) (P:=P)
      j.ground.regular.right j.ground.regular.finite first.le (priorGood a ⟨le_rfl,first⟩) present
    have eq := le_antisymm bt (le_of_not_gt fun n => absent (priorGood b ⟨ab.le,n⟩))
    exact prev (eq ▸ sw)
  obtain ⟨u,sw,step,_⟩ := Thirteen.prior j.ground.regular.finite (zero_le.trans_lt first) prev
  have was : P (j.h y u) := by
    rcases le_total a u with h|h
    · exact priorGood _ ⟨h,step.1⟩
    change P (j.A.h y u)
    rw [←throughout j.ground.regular.right step h first]
    exact priorGood a ⟨le_rfl,first⟩
  have active : (j.A.F (j.h y u)).kind.live := by rw [was.1.1]; trivial
  have occ := (j.ground.letters _ active).1
  obtain ⟨v,_,lag,time,_,read⟩ := Fourteen.observation j.ground.tests j.ground.regular.right
    j.ground.regular.finite sw step occ (safe k on t ⟨first.le,le_rfl⟩)
  have weak : v ∈ Set.Ico a t :=
    ⟨(lt_of_add_lt_add_right (warm.trans_lt time)).le,
      (lt_add_of_pos_right _ (by positivity : 0 < j.M.P.lower/4)).trans_le lag⟩
  have q := whole_earlyOn (seen v weak) inside on (young v weak)
  have links := j.whole_readOn on (seen v weak) (safe k on v ⟨weak.1,weak.2.le⟩)
  have h := j.whole_writeOn (j.physical (atTime j.h v) y _ read)
    (priorGood v weak).1.1 links (priorGood v weak).1.2
  exact ⟨⟨h.1,h.2.trans_lt q⟩,(covered_stays (j.physical (atTime j.h v) y _ read)
    (priorGood v weak).1.1 links (priorGood v weak).1.2).2⟩

theorem whole_survivesOn {i k : ℕ} (inside : 0 < i ∧ i+1 < j.s.Q) (on : k < j.s.Q)
    (warm : a+j.M.P.upper ≤ t) (safe : j.pitchGuard x a t)
    (seen : ∀ w ∈ Set.Ico a t, rowOn j.r j.h x w)
    (young : ∀ w ∈ Set.Ico a t, j.belowAtOn x i w) :
    member j.A (Nineteen.place j.s x k) t ∧
      (stateRow j.r j.h x t k).age.on < j.s.U-1 :=
  (j.whole_staysOn inside on warm safe seen young).1

end Stage

end
end Gacs.Paper.Frontier
