module

public import Gacs.Paper.Gap15.ClockCharge

/-! G · §16.4 → §20.2. Price the partially elapsed first dwell and every real observation of an earlier switch, including a blocker. No maximum over a guessed clock profile is used. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


/-- A pair of upper dwells buys the initial observation history.
The extra call handles a damaged countdown initially equal to zero. -/
def initialFee := p₁+3

def fresh (a : Time) (v : Time) := v ≤ a+2*j.s.high

variable {o : ℤ}

theorem initial_bank (h : j.fresh a v) (price : initialFee ≤ d) : j.bank a k d x v := by
  apply reserved_start
  change v + _ ≤ _
  have e : 2 + j.calls x v ≤ d := by
    have g : j.calls x v ≤ p₁+1 := (march_range _).2
    unfold initialFee at price
    omega
  have b := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr e) (zero_le : (0:Time) ≤ j.s.high)
  rw [Nat.cast_add,Nat.cast_ofNat,add_mul] at b
  exact (add_le_add_left h _).trans (by rw [add_assoc]; exact add_le_add_right b _)

theorem initial_read (h : j.fresh a v) (price : initialFee ≤ d) :
    Timed j.r j.h a ⟨x,v⟩ k d := by
  have b : 2 ≤ d := le_trans (by unfold initialFee;omega) price
  exact ⟨2,b,.base _ _ _ (by push_cast; exact h)⟩

/-- Every later observation of a resident uses a switched record
less than one upper dwell old. Charge exactly that record. -/
theorem looked_up (now : resident j.r j.h o ⟨x,v⟩)
    (soft : calm (headAt j.r j.h ⟨x,v⟩))
    (paid : ∀ t, t ≤ v → switch j.h x t → resident j.r j.h o ⟨x,t⟩ →
      calm (headAt j.r j.h ⟨x,t⟩) → j.bank a k d x t)
    (guarded : ¬ j.fresh a v → Gap15.viewed j.A x v) (price : initialFee ≤ d) :
    Timed j.r j.h a ⟨x,v⟩ k d := by
  by_cases small : j.fresh a v
  · exact j.initial_read small price
  have hi : j.A.M.P.upper ≤ v := by
    change j.s.high ≤ v
    exact le_of_not_gt fun g => small (g.le.trans (by rw [two_mul]; exact le_add_self.trans le_add_self))
  obtain ⟨w,lt,rem,stamp⟩ := Gap15.recent_live j.ground (guarded small) now.1 hi
  obtain ⟨t,low,sw,eq,last⟩ := Thirteen.latest j.ground.regular.right j.ground.regular.finite x v
  have near : v < t+j.s.high := rem.trans_le (add_le_add_left (last _ lt stamp) _)
  obtain ⟨same,_,age,rad⟩ := j.data_eq eq k
  have bank := paid _ low sw (by simpa only [resident,same] using now) (same ▸ soft)
  exact Reserved.at_time bank rfl age rad low near (march_range _).1

end Stage

end
end Gacs.Paper.Frontier
