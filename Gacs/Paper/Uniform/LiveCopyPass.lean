module

public import Gacs.Paper.Uniform.LiveNarrow

/-! G → §19.5. Each real issued call acts on the preparation
pins exactly as the information pass. This includes the two
legalizations of each word, later vote and random windows. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve Template Access
open scoped Classical
noncomputable section

variable (v : Visit)
def span := v.gap + 2*v.code

/-- First legalize the received left word twice, then the
right word twice, then the central utility word twice. -/
def firstSource (n : ℕ) :=
  if n == 2 then Slot.util else Slot.retrieved (n == 1)

def phase (b t : ℕ) : Action :=
  let r := t / span v
  let k := t % span v
  if 3 ≤ r then tallyInto b
  else if k < v.gap then id
  else if k < v.gap + v.code then transfer (2*b) 36
  else transfer 36 (38+2*r)

def stage (n : ℕ) : Action :=
  if n = 0 then transfer 2 18
  else if n = 1 then transfer 4 16
  else if n = 2 then transfer 131 133
  else if n = 3 then transfer 6 20
  else if n = 4 then transfer 132 134
  else id

def pre (r : ℕ) := if r = 0 then 6*v.legalPeriod else 0

def setup (r t : ℕ) : Action :=
  if t < pre v r then phase v (firstSource (t/(2*v.legalPeriod))) (t%v.legalPeriod)
  else stage ((t-pre v r)/v.code)

def perform (c : Clock) : Action :=
  if c.computing ∧ c.round < 3 ∧ c.unit ≤ c.tick ∧ c.tick < 2*c.unit then
    setup v c.round (c.tick-c.unit)
  else id

theorem source_limits (n : ℕ) : 1 ≤ firstSource n ∧ firstSource n ≤ 3 := by
  unfold firstSource Slot.util Slot.retrieved
  split
  · decide
  cases (n == 1) <;> decide

theorem legal (b t : ℕ) (l : 1 ≤ b) (r : b ≤ 3) :
    Does (v.legalize b t) (phase v b t) := by
  unfold Visit.legalize phase span
  dsimp only
  split
  · exact majority b l r
  split
  · exact idle
  split
  · exact bank v true b Slot.decoded _
  rw [show 38 + 2*(t/(v.gap+2*v.code)) = 2*Slot.check (t/(v.gap+2*v.code)) by
    unfold Slot.check; omega]
  exact bank v false Slot.decoded _ _

private theorem slot (r t : ℕ) (h : pre v r ≤ t) :
    Does (v.prepare r t) (stage ((t-pre v r)/v.code)) := by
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
    exact idle
  interval_cases n
  · exact bank v true _ _ _
  · exact bank v true _ _ _
  · exact latch v false _
  · exact bank v true _ _ _
  · exact latch v true _

theorem prepare (r t : ℕ) : Does (v.prepare r t) (setup v r t) := by
  rw [setup]
  split
  · rename_i h
    have zero : r = 0 := by unfold pre at h; split at h <;> omega
    subst r
    simp [pre] at h
    simp only [Visit.prepare,beq_self_eq_true,decide_eq_true h,Bool.true_and,ite_true]
    exact legal v _ _ (source_limits _).1 (source_limits _).2
  exact slot v r t (by omega)

theorem flags (t : ℕ) : Does (v.flags t) id := by
  unfold Visit.flags
  dsimp only
  split
  · exact idle
  split
  · exact idle
  split
  · exact aside v _ _ _ _ (by unfold watch Slot.flag;have := Bool.toNat_le (decide (4 ≤ t/(v.gap+v.code)));omega)
  exact aside v _ _ _ _ (by unfold watch Slot.flagCheck;omega)

theorem run (c : Clock) : Does (v.compute c) (perform v c) := by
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
    exact idle
  rename_i active
  have yes : c.computing = true ∧ c.round < 3 := by simpa using active
  split
  · split
    · rw [ite_eq_right (by omega)]
      exact flags v _
    rw [ite_eq_right (by omega)]
    exact idle
  split
  · rw [ite_eq_left (by exact ⟨yes.1,yes.2,by omega,by omega⟩)]
    exact prepare v _ _
  have stop : ¬ (c.computing = true ∧ c.round < 3 ∧ c.unit ≤ c.tick ∧ c.tick < 2*c.unit) :=
    by omega
  rw [ite_eq_right stop]
  split
  · apply later v
    · unfold watch Slot.vote; omega
    · intro j h; cases h
  split
  · apply later v
    · unfold watch Slot.work; omega
    · intro j h; cases h
  exact idle

end
end Gacs.Paper.Uniform.Live.Systematic
