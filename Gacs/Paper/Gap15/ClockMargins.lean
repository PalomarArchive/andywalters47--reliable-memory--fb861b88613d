module

public import Gacs.Paper.Gap15.ClockIsland

/-! G · §16.4 → §20.2. The wide guard around an adjacent address pays the whole trace band. Interior time margins buy the lower lookback and forward receipts on the same guard. -/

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

/-- The band of any visible neighbor, touching or not. -/
theorem arm_visible (clear : Twenty.guarded j.r j.h x r₀ true)
    (center : |o-x| ≤ 2*(j.s.next.B:ℤ))
    (start : r₀+3*j.s.high < a+2*j.s.next.high)
    (stop : b+3*j.s.high ≤ r₀+3*j.s.next.high) : j.protectedBand o r₀ a b := by
  intro z site t lo hi
  have place : z ∈ Ten.I j.s.next.B x true := by
    unfold reach at site
    rw [abs_le] at center
    rw [Ten.in_I]
    simp only [ite_true]
    omega
  have paid : Ten.active j.s.next.high r₀ t := by
    refine ⟨?_,hi.trans stop⟩
    have e := start.trans (add_lt_add_left lo (2*j.s.next.high))
    rw [add_right_comm t] at e
    exact lt_of_add_lt_add_right e
  exact ⟨paid,fun bad => clear t paid ⟨z,place,bad⟩⟩

theorem arm_watch (clear : Twenty.guarded j.r j.h x r₀ true)
    (center : |o-x| ≤ (j.s.next.B:ℤ))
    (start : r₀+3*j.s.high < a+2*j.s.next.high)
    (stop : b+3*j.s.high ≤ r₀+3*j.s.next.high) : j.protectedBand o r₀ a b :=
  j.arm_visible clear (center.trans (by omega)) start stop

/-- The same band from a guard centered at most one body away. -/
theorem flank_watch (clear : j.flanked x r₀)
    (center : |o-x| ≤ (j.s.next.B:ℤ))
    (start : r₀+3*j.s.high < a+2*j.s.next.high)
    (stop : b+3*j.s.high ≤ r₀+3*j.s.next.high) : j.protectedBand o r₀ a b := by
  obtain ⟨c,near,held⟩ := clear
  refine j.arm_visible held ?_ start stop
  rw [abs_le] at near center ⊢
  omega

end Stage

end
end Gacs.Paper.Frontier
