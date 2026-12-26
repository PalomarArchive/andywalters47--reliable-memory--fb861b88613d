module

public import Gacs.Paper.S17.HeldCharge
public import Gacs.Paper.S17.RimTests

/-! G → F. The short interval permits actual receipts but no complete releases at any newly granted site. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Gap15.Fields A}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ}

variable {j : Bool}

/-- Begin tracing grants after the warm-up for old reads. -/
def startRim (s : Level) (a : Time) := a+2*s.high

/-- The extra two dwells after the accounting start let an
unbroken column reach back through a complete earlier switch. -/
def beginRim (s : Level) (a : Time) := a+4*s.high

theorem warmRim (s : Level) (a : Time) :
    a+s.high < startRim s a ∧ startRim s a+s.high < beginRim s a := by
  have h := (limits s).2.2.1.trans_le (limits s).2.2.2.1
  unfold startRim beginRim
  rw [add_assoc,←add_one_mul]
  exact ⟨add_lt_add_right (lt_mul_of_one_lt_left h (by norm_num)) _,
    add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num) h) _⟩

/-- The ratio 3/2 is charged even for the initial clock.
The observation is shorter than a new 14.22 countdown. -/
theorem beforeRelease (s : Level) :
    11000000000*s.high < (Boundary.clearDelay:Time)*s.low := by
  apply lt_of_mul_lt_mul_left _ (show (0:Time) ≤ 2 by norm_num)
  have l := (limits s).2.2.1
  rw [mul_left_comm,←mul_assoc (2:Time) _ s.low]
  refine (mul_le_mul_of_nonneg_left (limits s).2.2.2.2 (by norm_num : (0:Time) ≤ 11000000000)).trans_lt ?_
  rw [←mul_assoc,show Boundary.clearDelay = 18195485088 by decide]
  exact mul_lt_mul_of_pos_right (by norm_num) l

namespace RimTests
variable (w : RimTests A o y j a b)
include w

/-- All charged lower steps lie in the attribution reserve. -/
theorem short : b ≤ a+reachSpan s := by
  refine w.span.trans (add_le_add_right ?_ _)
  unfold reachSpan
  apply mul_le_mul_of_nonneg_right _ zero_le
  exact_mod_cast (by have := Frontier.reach_modulus s; omega : 11000000000 ≤ 10000000*s.Q)

/-- Delete an initial part of the switch test without
affecting level or side information. -/
theorem scan (h : i ≤ 120) (t' : t ≤ b) :
    Column A ((ray s y j).place i) (startRim s a) t := by
  have d := (w.columns i h).short t'
  have e : a ≤ startRim s a := le_self_add
  exact {d with ready := d.ready.trans e, check := fun _ h => d.check _ ⟨e.trans_lt h.1,h.2⟩, other := fun side _ h => d.other side _ ⟨e.trans h.1,h.2⟩}

/-- The charge on every unbroken interval is monotone. -/
theorem nonrise (d : ClearClock p q) :
    Cooling p (ray s y j) (startRim s a) b 120 := by
  intro i h u v t g stop f alive
  have c := w.columns i h
  have l := (warmRim s a).1.trans t
  have k := w.see i h u ⟨le_self_add.trans l.le,g.trans stop⟩
  rw [← c.high] at l
  exact c.held_nonrise d l g stop f alive k w.short

/-- Each actual site k lies k pitches inward, and the motion
from k to k+1 always has the same physical direction. -/
theorem back :
    Gap15.near A ((ray s y j).place i) j = (ray s y j).place (i+1) := by
  unfold Gap15.near
  rw [(w.columns 0 (by decide)).width]
  cases j <;> simp [ray,Ten.shift,sign] <;> ring

/-- The neighbor toward the disputed end has the preceding
index, for either physical orientation. -/
theorem aheadAt :
    Gap15.near A ((ray s y j).place (i+1)) (!j) = (ray s y j).place i := by
  rw [← w.back]
  exact back_site _ _ _

end RimTests

end
end Gacs.Paper.Seventeen.Locus
