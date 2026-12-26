module

public import Gacs.Paper.Gap15.ClockGrowth

/-! G · §16.4 → §20.2. Outside the scar, turn the physical growth-only case on p.168 into the charged wait estimate. The number of periods or calls is never an input. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}

/-- Direct checks on the two physical records. A still-live
predecessor has a running clock. At zero it has no cross-period
refusal. At the last age it is a member that has yet to wrap.
A predecessor that is not live can activate only an extension. -/
def onFront (x : ℤ) (w v : Time) :=
  let c := headAt j.r j.h ⟨x,w⟩
  let d := headAt j.r j.h ⟨x,v⟩
  (c.kind.live →
    calm c ∧ c.frozen.val = 0 ∧
    (c.age.val = 0 → ∀ u, w ≤ u → u < v → noSplitWait (Control.cells (j.inputAt x u))) ∧
    (c.age.val = j.s.U-1 → c.kind = .member ∧ d.age.val ≠ 0 ∧
      (c.doomed = true → c.addr.val = center j.s))) ∧
  (¬c.kind.live → d.kind ≠ .member)

def armsOnly (o : ℤ) (a b : Time) :=
  ∀ x t, ¬j.fresh a t → t ≤ b → switch j.h x t → resident j.r j.h o ⟨x,t⟩ → calm (headAt j.r j.h ⟨x,t⟩) →
    ∀ w, switch j.h x w → Seven.nextSwitch j.h x w t → j.onFront x w t

theorem front_live (step : j.onFront x w v) (kind : (headAt j.r j.h ⟨x,w⟩).kind.live) :
    j.ordinary x w v := by
  obtain ⟨soft,cold,zero,high⟩ := step.1 kind
  let c := headAt j.r j.h ⟨x,w⟩
  by_cases l : c.age.val = j.s.U-1
  · exact .inr ⟨(high l).1,cold,l,(high l).2⟩
  have u : c.age.val < j.s.U := c.age.isLt
  refine .inl ⟨kind,cold,?_,show c.age.val < j.s.U-1 by omega,soft⟩
  rcases Nat.eq_zero_or_pos c.age.val with a|a
  · exact .inr (zero a)
  exact .inl a

theorem price_growth (run : j.armRun o a b) (stage : j.armsOnly o a b) :
    j.affordable o a b := by
  obtain ⟨dates,count,all⟩ := j.covers_arms run
  refine ⟨dates,?_,four_charges count⟩
  intro x v deep late sw now soft w old pair critical
  have step := stage _ _ deep late sw now soft _ old pair
  have birth : ¬(headAt j.r j.h ⟨x,w⟩).kind.live := fun l => critical (j.front_live step l)
  have at' : a ≤ v := le_self_add.trans (lt_of_not_ge deep).le
  obtain ⟨m,rfl,ex⟩ := j.on_arm now (step.2 birth)
  have mem := all m v at' late ⟨ex,sw,w,pair,birth⟩
  exact ⟨fun p => birth p.1,⟨fun l => (birth l).elim,step.2⟩,v,mem,le_rfl,lt_add_of_pos_right _
    (by have := j.M.P.pos;positivity)⟩

end Stage

end
end Gacs.Paper.Frontier
