module

public import Gacs.Paper.Uniform.LiveEntryModel

/-! §19.5. The low wide projection covers the full Compute
calendar, including both output windows. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.Recover
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Repair
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z : ℕ}


variable (v : Visit)
theorem legal (b t : ℕ) (_l : 1 ≤ b) (r : b ≤ 3) :
    Models (v.legalize b t) (phase v b t) := by
  unfold Visit.legalize phase Systematic.span
  dsimp only
  split
  · exact voteLow r
  split
  · exact idleOp
  split
  · exact copyLow (a:=b) (b:=Slot.decoded) v true (by omega) (by decide) (by unfold watch Slot.decoded;omega) _
  rw [show 38 + 2*(t/(v.gap+2*v.code)) = 2*Slot.check (t/(v.gap+2*v.code)) by
    unfold Slot.check; omega]
  exact copyLow (a:=Slot.decoded) (b:=Slot.check (t/(v.gap+2*v.code))) v false
    (by decide) (by unfold Slot.check;omega) (by have := Nat.zero_le (t/(v.gap+2*v.code)); unfold watch Slot.check;right;left;omega) _

private theorem slot (r t : ℕ) (h : pre v r ≤ t) :
    Models (v.prepare r t) (stage ((t-pre v r)/v.code)) := by
  have stop : ¬(r = 0 ∧ t < 6*v.legalPeriod) := by
    rintro ⟨rfl,u⟩
    simp [pre] at h
    omega
  simp only [Visit.prepare, Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    ite_eq_right stop]
  unfold pre at *
  generalize (t - if r = 0 then 6*v.legalPeriod else 0)/v.code = n
  unfold stage
  by_cases e : 5 ≤ n
  · simp only [show n ≠ 0 by omega,show n ≠ 1 by omega,show n ≠ 2 by omega,
      show n ≠ 3 by omega,show n ≠ 4 by omega,ite_false,e,ite_true]
    exact idleOp
  interval_cases n
  · exact copyLow (a:=1) (b:=9) v true (by decide) (by decide) (by unfold watch;omega) _
  · exact copyLow (a:=2) (b:=8) v true (by decide) (by decide) (by unfold watch;omega) _
  · exact gapJob v false _
  · exact copyLow (a:=3) (b:=10) v true (by decide) (by decide) (by unfold watch;omega) _
  · exact gapJob v true _

theorem prepare (r t : ℕ) : Models (v.prepare r t) (setup v r t) := by
  rw [setup]
  split
  · rename_i h
    have zero : r = 0 := by unfold pre at h; split at h <;> omega
    subst r
    simp [pre] at h
    simp only [Visit.prepare,beq_self_eq_true,decide_eq_true h,Bool.true_and,ite_true]
    exact legal v _ _ (source_limits _).1 (source_limits _).2
  exact slot v r t (by omega)

theorem flags (t : ℕ) : Models (v.flags t) id := by
  have job (j : Bool) (r : Track) (b n : ℕ) : Models (v.work (.adjacent j) true r (whole b) n) id := by
    have empty : (wires ⟨v.s,v.addr,n,.adjacent j,true,r,whole b⟩).wide = {} := by
      change ribbon _ = _
      unfold ribbon
      cases j <;> simp [Scope.number]
    apply skipped
    intro k _
    refine ⟨rfl, fun o l _ p => ?_⟩
    change (Live.merge o (wires ⟨v.s,v.addr,n,.adjacent j,true,r,whole b⟩).wide).put = none ∧
      Mail.code (Live.merge o (wires ⟨v.s,v.addr,n,.adjacent j,true,r,whole b⟩).wide) k false = _
    rw [empty]
    exact ⟨l,p⟩
  unfold Visit.flags
  dsimp only
  split
  · exact idleOp
  split
  · exact idleOp
  split <;> exact job _ _ _ _

theorem run (c : Clock) : Models (v.compute c) (perform v c) := by
  unfold Visit.compute perform
  simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq]
  split
  · rename_i h
    have k : ¬ (c.computing = true ∧ c.round < 3 ∧ c.unit ≤ c.tick ∧ c.tick < 2*c.unit) := by
      rintro ⟨a,b,_⟩
      rcases h with h|h
      · simp [a] at h
      omega
    rw [ite_eq_right k]
    exact idleOp
  rename_i active
  have yes : c.computing = true ∧ c.round < 3 := by simpa using active
  split
  · split
    · rw [ite_eq_right (by omega)]
      exact flags v _
    rw [ite_eq_right (by omega)]
    exact idleOp
  split
  · rw [ite_eq_left (by exact ⟨yes.1,yes.2,by omega,by omega⟩)]
    exact prepare v _ _
  have stop : ¬ (c.computing = true ∧ c.round < 3 ∧ c.unit ≤ c.tick ∧ c.tick < 2*c.unit) :=
    by omega
  rw [ite_eq_right stop]
  split
  · apply noOutput v .result .cpt
    · left; rfl
    · unfold Slot.vote Slot.inner; simp; omega
    · unfold watches watch Slot.vote; omega
  split
  · apply noOutput v .random .rand
    · right; rfl
    · decide
    · unfold watches Slot.work;omega
  exact idleOp

end
end Gacs.Paper.Uniform.Live.Systematic.Recover
