module

public import Gacs.Paper.Uniform.BootProgram

/-! I → 19.5. The guard is the genuine live-kind test on
the old center. Each parameter slice has width at most one,
including on malformed or undersized auxiliary layouts. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template.Boot
open Nine Twelve Frontier
open scoped Classical
noncomputable section

variable (x : Sample)

theorem enabled (t : Slice) (op : Operation) (args : List Source) :
    Nine.enabled (specialize x.F ⟨guard,t,op,args⟩) x.triple ↔ live x := by
  have e : operand x.F kind = kind := rfl
  simp only [Nine.enabled,specialize,guard,List.map_cons,List.map_nil,List.mem_singleton,
    forall_eq,holds,e,rank,List.sum_cons,List.sum_nil,add_zero]
  rw [live,(ranking.2 _)]
  change (-1 : ℤ) * _ ≤ -2 ↔ 1 < _
  omega

private theorem tests (t : Slice) (op : Operation) (args : List Source) :
    ∀ a ∈ (Instruction.mk guard t op args).tests, ∀ v ∈ a.1, declared x.q x.F v.2.field := by
  simp only [guard,List.mem_singleton,forall_eq]
  exact guard_legal x

private theorem one : maximum x.F (area top atUtility) ≤ 1 := by
  have q : Uniform.low x.F top.endpoint = mark x 0 := by
    change asNat (x.F[25]?.getD []) = _
    exact digits_value _
  rw [maximum,area]
  change Uniform.high x.F atUtility.endpoint - Uniform.low x.F top.endpoint ≤ 1
  rw [atUtility.top,q]
  have := chain x
  omega

theorem legal (w : Rows) : wellFormed (rules w) x.F x.q := by
  intro i h
  unfold rules make at h
  iterate 4 rw [List.mem_cons] at h
  rcases h with rfl|rfl|rfl|rfl|h
  · refine ⟨tests x _ _ _,?_,area_good top atUtility x,Nat.zero_le _,one x⟩
    simp only [answer,List.mem_singleton,forall_eq]
    exact area_good origin prefixEnd x
  · exact ⟨tests x _ _ _,by simp [measure],area_good countEnd top x,trivial,trivial⟩
  · exact ⟨tests x _ _ _,by simp [prefixLen],area_good prefixEnd countEnd x,trivial,trivial⟩
  · exact ⟨tests x _ _ _,by simp [register],area_good origin prefixEnd x,
      ⟨addr.term,rfl,addr.small.trans (by decide),addr.names x⟩,trivial⟩
  exact w.legal x _ h

end
end Gacs.Paper.Uniform.Template.Boot
