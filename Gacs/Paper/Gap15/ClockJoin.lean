module

public import Gacs.Paper.Gap15.ClockAllow
public import Gacs.Paper.Gap15.ClockEndpoint

/-! G · §16.4 → §20.2. Join the two budgeted traces without supplying a path across the island. The inputs at the seam are raw cell ages. A reset may wind once if the last observation is early. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {r₀ : Time}

def nearTurn (i : Event) (l : ℕ) :=
  l = 0 ∨ l = 1 ∧ (headAt j.r j.h i).age.val ≤ 2*j.s.Q

/-- Check only the terminal member when the damaged span
contains it. Otherwise compare the two-dwell shelf of the
resumed run against a single actual earlier observation. -/
def reconnect (o : ℤ) (i : Event) (b : Time) (v : Event) :=
  ∃ l, j.nearTurn v l ∧
    ((v.t ≤ b ∧ age j.r j.h i 0 ≤ age j.r j.h v l + 2*j.s.Q) ∨
      (b ≤ v.t ∧ j.aboard o i b v.t 0 l (2*j.s.Q)))

theorem bridge_time (earlier : a < i.t + Nineteen.lookback j.s)
    (span : b ≤ a+36*j.s.high) :
    b+(initialFee:Time)*j.s.high ≤ i.t+(hopTime j.s:Time)*j.s.high := by
  have eq : (Nineteen.lookback j.s:Time) = (2*j.s.Q:Time)*j.s.high := by
    unfold Nineteen.lookback Level.high;push_cast;rfl
  rw [eq] at earlier
  have fall := span.trans (add_le_add_left earlier.le (36*j.s.high))
  exact (add_le_add_left fall ((initialFee:Time)*j.s.high)).trans_eq (by
    unfold hopTime;push_cast;ring)

theorem join_at (path : Timed j.r j.h r₀ i 0 (stripBudget j.s))
    (fromHome : radius j.r j.h i ≤ 2*j.s.Q)
    (before : i.t ≤ a) (early : a < i.t + Nineteen.lookback j.s)
    (ok : a ≤ b) (span : b ≤ a+36*j.s.high)
    (start : a ≤ v) (now : resident j.r j.h o ⟨x,v⟩)
    (soft : calm (headAt j.r j.h ⟨x,v⟩))
    (clean : j.clearBand o b v) (charges : b ≤ v → j.affordable o b v)
    (meet : j.reconnect o i b ⟨x,v⟩) :
    ∃ l, j.nearTurn ⟨x,v⟩ l ∧ Timed j.r j.h r₀ ⟨x,v⟩ l (totalCost j.s) := by
  obtain ⟨l,limit,h⟩ := meet
  refine ⟨l,limit,?_⟩
  have money := j.bridge_time early span
  rcases h with ⟨short,loss⟩|⟨late,loss⟩
  · have e : Reserved j.r j.h r₀ ⟨x,v⟩ l (stripBudget j.s+hopCost j.s) initialFee :=
      path.bridge (before.trans start) ((add_le_add_left short _).trans money) loss
        (fromHome.trans le_add_self)
    have one : 1 ≤ initialFee := by decide
    have z : v < v+j.s.high := lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered)
    exact (Reserved.at_time (q:=⟨x,v⟩) e rfl rfl rfl le_rfl z one).weaken (Nat.le_add_right _ _)
  exact j.after_gap clean (charges late)
    (j.bridge_at path (before.trans ok) money fromHome loss (fun _ => le_rfl)) late le_rfl now soft

end Stage

end
end Gacs.Paper.Frontier
