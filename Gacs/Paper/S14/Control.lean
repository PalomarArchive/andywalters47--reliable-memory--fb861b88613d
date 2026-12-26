module

public import Gacs.Paper.S14.EndHeal

/-! Algorithm 14.22 and the distinction in the
proof of 15.14. A retained positive Healing value
may have a higher neighbor. A newly revived cell
receives a value one higher than its parent. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)
variable {s : Level} (u : Input (Repair s)) (w : Counter p₂)

def anyExposed := ∃ j, exposed (repairCells u) j
/-- A member at a true end, looking outward. That port cannot hold its child. -/
def endPort (x : Repair s) (j : Bool) := x.kind = .member ∧ endCell j x.toHead
/-- End guard: a load shown across the member's own true end is ignored. -/
def higher := ∃ j, ¬endPort u.center j ∧ u.center.healing.val < (u.side j).healing.val

def control : Reach × Bool × Counter p₂ :=
  let step := waitStep (decide (anyExposed u)) w
  if anyExposed u then
    (u.center.healing,u.center.decaying || step.1,step.2)
  else if higher u then
    (u.center.healing,true,step.2)
  else (0,false,step.2)

/-- The exposed branch has priority, so even an
already higher neighbor need not put the cell into
decay immediately. -/
theorem slow_decay (h : anyExposed u) :
    (control u w).1 = u.center.healing ∧
    ((control u w).2.1 = true ↔ u.center.decaying = true ∨ w.val = 1) ∧
    (control u w).2.2 = (waitStep true w).2 := by
  simp [control,h,fires]

/-- In the absence of exposure and in the
presence of a higher neighbor the prior count
survives, Decaying becomes true immediately,
and the delayed invocation is reloaded. -/
theorem fast_decay (m : ¬anyExposed u) (h : higher u) :
    control u w = (u.center.healing,true,loaded p₂) := by
  simp [control,m,h,waitStep]

/-- With neither guard, both fields reset. -/
theorem cleared (m : ¬anyExposed u) (h : ¬higher u) :
    control u w = (0,false,loaded p₂) := by
  simp [control,m,h,waitStep]

/-- A nonzero count from Control-decay was
already present and is explained by exposure
or a larger observed neighbor. The larger record
need not yet be known to be a sibling. -/
theorem survives (h : 0 < (control u w).1.val) :
    (control u w).1 = u.center.healing ∧
    (anyExposed u ∨
      ∃ j, (control u w).1.val < (u.side j).healing.val ∧
        (control u w).2.1 = true) := by
  by_cases p : anyExposed u
  · exact ⟨(slow_decay u w p).1,Or.inl p⟩
  by_cases g : higher u
  · rw [fast_decay _ _ p g]
    obtain ⟨j,_,t⟩ := g
    exact ⟨rfl,Or.inr ⟨j,t,rfl⟩⟩
  rw [cleared _ _ p g] at h
  exact False.elim ((Nat.lt_irrefl 0) h)

/-- At a maximal count without exposure a
nonzero value cannot survive another application. -/
theorem maximal_clears (h : u.center.healing.val = healSpan) (b : ¬anyExposed u) :
    (control u w).1 = 0 := by
  have t : ¬higher u := by
    rintro ⟨j,_,k⟩
    have v := (u.side j).healing.isLt
    omega
  rw [cleared u w b t]

/-- Only a new animation, in contrast, uses the
smaller donor value. The receiver was latent and
the stored value is positive and at most heal-span. -/
theorem healed_from {j : Bool} (c : Counter p₁)
    (b : healAction u j c = .animate) :
    u.center.kind = .latent ∧ exposedDonor u j ∧
    (u.side j).healing.val+1 = (receiveNumber u j c).val ∧
    0 < (receiveNumber u j c).val ∧ (receiveNumber u j c).val ≤ healSpan := by
  have z := (heal_animates _ _ _).mp b
  obtain ⟨e,p,d⟩ := receives_number u j c
    ⟨z.1,(fires _).mpr z.2.1,(picks_heal _ _).mpr z.2.2.1⟩
  exact ⟨z.1,d,e.symm,by omega,by omega⟩

end
end Gacs.Paper.Fourteen
