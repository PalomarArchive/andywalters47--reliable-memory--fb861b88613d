module

public import Gacs.Paper.Gap15.ClockFerry
public import Gacs.Paper.Gap15.ClockSlots
public import Gacs.Paper.Gap15.ClockReach

/-! G · §16.4 → §20.2. Use the same commitment argument after an island or a boundary. All the data required after a restart are observed ages in two dwells, irrespective of the number of sites. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {r₀ : Time} {dates : Finset Time}

def fuel (dates : Finset Time) := initialFee + jumpFee * dates.card

theorem slotted_read (dry : j.clearBand o a b) (events : j.slotted o a b dates)
    (k : ℕ) (hi : v ≤ b) (now : resident j.r j.h o ⟨x,v⟩)
    (soft : calm (headAt j.r j.h ⟨x,v⟩)) :
    Timed j.r j.h a ⟨x,v⟩ k (fuel dates) :=
  (j.priced_read (j.clear_view dry) (j.fund_slots events)
    (fun q => (credit_bounds dates q).1) (credit_order _) k hi now soft).weaken (credit_bounds _ _).2

theorem right_hand (dry : j.clearBand o a b) (events : j.slotted o a b dates)
    (start : j.boundary o r₀ a b k (fun _ => d))
    (lo : a ≤ v) (hi : v ≤ b) (now : resident j.r j.h o ⟨x,v⟩)
    (soft : calm (headAt j.r j.h ⟨x,v⟩)) :
    Timed j.r j.h r₀ ⟨x,v⟩ k (d + fuel dates) := by
  let f (t : Time) := d + credit dates t
  have money : j.budgeted o a b f := by
    intro x t l h s r c₀ w p c
    rcases j.fund_slots events x t l h s r c₀ w p c with b|⟨g,past,z⟩
    · exact .inl b
    refine .inr ⟨g,past,fun u lag => ?_⟩
    unfold f
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left (z u lag) d
  have root : j.boundary o r₀ a b k f :=
    fun x t l r h z c₀ => Reserved.weaken (start x t l r h z c₀) (Nat.le_add_right d _)
  exact (j.after_read (j.clear_view dry) money
    (fun _ _ q => Nat.add_le_add_left (credit_order dates q) d) root lo hi now soft).weaken
      (Nat.add_le_add_left (credit_bounds _ _).2 d)

/-- If the interrupt comes right at the start, simply charge
the initial interval. No endpoint age comparison is needed. -/
theorem late_start (dry : j.clearBand o a b) (events : j.slotted o a b dates)
    (time : a+(initialFee:Time)*j.s.high ≤ r₀+(d:Time)*j.s.high)
    (hi : v ≤ b) (now : resident j.r j.h o ⟨x,v⟩)
    (soft : calm (headAt j.r j.h ⟨x,v⟩)) :
    Timed j.r j.h r₀ ⟨x,v⟩ k (d + fuel dates) := by
  by_cases lo : a ≤ v
  · apply j.right_hand dry events _ lo hi now soft
    intro x t _ h _ _ _
    exact reserved_start (by
      have c : 2+j.calls x t ≤ initialFee := by
        have l : j.calls x t ≤ p₁+1 := (march_range _).2
        unfold initialFee;omega
      have e := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr c) (zero_le : (0:Time) ≤ j.s.high)
      rw [Nat.cast_add,Nat.cast_ofNat,add_mul] at e
      exact ((add_le_add_left h _).trans (by rw [add_assoc];exact add_le_add_right e _)).trans time)
  exact ⟨d,Nat.le_add_right _ _,.base _ _ _ ((le_of_not_ge lo).trans (le_self_add.trans time))⟩

end Stage

end
end Gacs.Paper.Frontier
