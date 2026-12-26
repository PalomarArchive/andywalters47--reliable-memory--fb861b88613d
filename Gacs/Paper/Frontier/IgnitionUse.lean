module

public import Gacs.Paper.Frontier.Ignition

/-! §§19–21. An upper body is backed by the cycle's physical entry, including the first one. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Ignition
open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {x : ℤ} {t : Time}


/-- Every occupied decoded observation comes from a genuine
period capture with acceptance and present content. The date can
be earlier than the displayed sample. -/
theorem fromUpper (live : j.U.L.present (decoded j.r j.h x t)) :
    ∃ u ≤ t, WorkBand.Cycle.Entry j x u := by
  obtain ⟨v,old,_,eq⟩ := Nineteen.actual j.r j.h j.gridline live
  have yes : j.U.L.present (retained j.r j.h x v) :=
    (congrArg j.U.L.present eq).mp live
  obtain ⟨z,cur,ok,write⟩ := retained_present (r:=j.r) (h:=j.h) (x:=x) (v:=v) j.gridline yes
  exact ⟨z,cur.1.2.1.trans old.1,cur.1.1,ok,(congrArg j.U.L.present write).mp yes⟩

/-- This is the first entry at the witnessed origin. No uniqueness
of a colony over all space is needed. -/
theorem earliest (hit : WorkBand.Cycle.Entry j x t) :
    ∃ u ≤ t, first g j x u := by
  let P := fun n : ℕ => WorkBand.Cycle.Entry j x (n:Time)
  obtain ⟨k,rfl⟩ := grid_candidate j.r j.h x j.gridline hit.1.1
  have exists₀ : ∃ n, P n := ⟨k,hit⟩
  refine ⟨(Nat.find exists₀ : Time),?_,Nat.find_spec exists₀,?_⟩
  · exact_mod_cast Nat.find_min' exists₀ (show P k from hit)
  intro r prior h
  obtain ⟨m,rfl⟩ := grid_candidate j.r j.h x j.gridline h.1.1
  exact Nat.find_min exists₀ (show m < Nat.find exists₀ by exact_mod_cast prior) h

/-- Conditional on the actual stopped requests and growth
obligations, §21.11 now hands a first entry or the paid series
to the original argument. Existence of the pursuit stays open. -/
theorem firstBody : FirstBody := by
  intro g j x p y ready clean
  by_cases arrives : Lift21.arrived p.orbit j.w j.n x
  case neg =>
    obtain ⟨path⟩ := ready
    exact Or.inr (Lift21.pursued j.trial p.orbit j.n x (p.germ j.n) j.w path clean ⟨clean,arrives⟩)
  obtain ⟨z,t,d,l,h,_,time,paint⟩ := arrives
  rw [see_hist,Layer.paint] at paint
  split at paint
  · rename_i bright
    have live : j.U.L.present (decoded j.r j.h z t) := bright
    obtain ⟨r,rt,entry⟩ := fromUpper live
    obtain ⟨u,ur,first₀⟩ := earliest entry
    exact Or.inl ⟨z,u,l,h,ur.trans (rt.trans time),first₀⟩
  contradiction

end
end Gacs.Paper.Frontier.Ignition
