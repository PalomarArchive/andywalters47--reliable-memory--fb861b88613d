module

public import Gacs.Paper.Gap15.ClockJoin
public import Gacs.Paper.Gap15.ClockMargins

/-! G · §16.4 → §20.2. Use the decoder before and after an affected interval. The short clocks and both endpoint addresses are supplied by decoding itself. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage.Pending
variable {p : Design} {δ : ℝ} {j : Stage p δ} (e : j.Pending)

def settled (t : Time) :=
  ∀ a b, e.u ≤ a → a ≤ b → b ≤ t → j.clearBand e.y a b → j.affordable e.y a b

def seat (i : ℕ) (v : Time) : Event := ⟨Nineteen.place j.s e.y i,v⟩

/-- A local age comparison is needed only across actual
damage, away from the initial and terminal cuts. Pick either
side of the colony at both observations. -/
def compares (t : Time) :=
  ¬j.clearBand e.y e.u t →
    ∀ a b, e.u < a → a ≤ t → a ≤ b → b ≤ a + 36*j.s.high →
      j.clearBand e.y e.u a → j.clearBand e.y b t →
      ∀ w, Nineteen.last j.r j.h e.y w a →
        ∃ i < j.s.Q, ∃ n < j.s.Q, j.reconnect e.y (e.seat i w) b (e.seat n t)

theorem on_left (lastAt : Nineteen.last j.r j.h e.y t e.v)
    (rows : ∀ i < j.s.Q, resident j.r j.h e.y (e.seat i t) ∧
      (headAt j.r j.h (e.seat i t)).addr.val = (i:ℤ))
    (atLeft : t ≤ e.u ∨ j.clearBand e.y e.u t) (normal : e.settled t) :
    Nonempty (Slow j.r j.h e.u e.v) := by
  have q : 0 < j.s.Q := by have := (stages j.s).1;omega
  obtain ⟨r,d⟩ := rows 0 q
  by_cases early : t ≤ e.u
  · exact e.of_timed lastAt q d
      (j.initial_read (x:=Nineteen.place j.s e.y 0) (v:=t) (k:=0)
        (early.trans le_self_add) le_rfl) (.inl rfl) (baseline _)
  have clear := atLeft.resolve_left early
  have on := normal _ _ le_rfl (le_of_not_ge early) le_rfl clear
  have h := j.first_strip clear on 0 le_rfl r (e.last_calm lastAt q)
  exact e.of_timed lastAt q d (h.weaken (show stripBudget j.s ≤ totalCost j.s by
    unfold totalCost;omega)) (.inl rfl) (fits_gap _).1

theorem on_right (lastAt : Nineteen.last j.r j.h e.y t e.v)
    (rows : ∀ i < j.s.Q, resident j.r j.h e.y (e.seat i t) ∧
      (headAt j.r j.h (e.seat i t)).addr.val = (i:ℤ))
    (ab : e.u ≤ b) (span : b ≤ e.u+36*j.s.high)
    (clean : j.clearBand e.y b t) (normal : e.settled t) :
    Nonempty (Slow j.r j.h e.u e.v) := by
  have q : 0 < j.s.Q := by have := (stages j.s).1;omega
  obtain ⟨r,d⟩ := rows 0 q
  have paid : b+(initialFee:Time)*j.s.high ≤ e.u+(hopCost j.s:Time)*j.s.high := by
    have e' := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (fits_gap j.s).2)
      (zero_le : (0:Time) ≤ j.s.high)
    rw [Nat.cast_add,Nat.cast_ofNat,add_mul] at e'
    exact (add_le_add_left span _).trans (by rw [add_assoc];exact add_le_add_right e' _)
  have bound : b ≤ t → j.affordable e.y b t :=
    fun h => normal _ _ ab h le_rfl clean
  apply e.of_timed (k:=0) lastAt q d _ (.inl rfl) (fits_gap _).1
  rcases le_total b t with hi|lo
  · obtain ⟨days,x,y⟩ := bound hi
    exact (j.late_start clean x paid le_rfl r (e.last_calm lastAt q)).weaken (by unfold totalCost;omega)
  exact ⟨hopCost j.s,by unfold totalCost;omega,
    .base _ _ _ (lo.trans (le_self_add.trans paid))⟩

end Stage.Pending

end
end Gacs.Paper.Frontier
