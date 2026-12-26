module

public import Gacs.Paper.Gap15.Swept
public import Gacs.Paper.S14.Extend

/-! G → 16.1–3. Leave time for attribution before a competing active germ or extension can reach the terminal age. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level}

/-- The shrink reserve is taken out of payload time inside
the old period, leaving computation and retrieval unchanged. -/
def shrinkAges := 10200000000
def expandAges := 3000000000
def stopAt (s : Level) := s.U-shrinkAges*s.Q
def growAt (s : Level) := stopAt s-expandAges*s.Q
def funded (s : Level) := 2*(shrinkAges+expandAges) ≤ s.plan.R*s.next.P

/-- One lower bound on R pays for every level, including
the new growth and final shrink windows. -/
theorem affordable (h : 400000000 ≤ s.plan.R) : funded s := by
  have a := s.plan.wide
  have b : 81 ≤ s.next.P := (show 81 ≤ s.plan.a^2 by nlinarith).trans
    (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ s.n+1+1))
  exact (show 2*(shrinkAges+expandAges) ≤ 400000000*81 by decide).trans
    (Nat.mul_le_mul h b)

/-- The two changed windows fit exactly and at least half
the original payload window remains. This is a time budget,
not a proof of completion of the payload computation. -/
theorem funded.fit (h : funded s) :
    s.process + s.plan.R*s.next.P*s.Q/2 ≤ growAt s ∧
    stopAt s = growAt s + expandAges*s.Q ∧ s.U = stopAt s + shrinkAges*s.Q := by
  have e := Nat.mul_le_mul_right s.Q h
  rw [mul_assoc 2,add_mul] at e
  unfold growAt stopAt Level.U Level.stop Level.growing
  omega

/-- Earlier end of expansion is never beyond the old cutoff. -/
theorem stop_le (s : Level) : stopAt s ≤ s.stop := by
  have e := Nat.mul_le_mul_right s.Q (show 4 ≤ shrinkAges by decide)
  unfold stopAt Level.U
  omega

/-- The old channel window ends before the adjusted expansion
cutoff. -/
theorem funded.retrieved (h : funded s) : s.compute ≤ stopAt s :=
  (stages s).2.2.1.le.trans (le_self_add.trans
    (h.fit.1.trans (by rw [h.fit.2.1]; exact le_self_add)))

/-- The acceptance test of 14.8/10 changes only the two
numerical growth endpoints. The channel test is unchanged. -/
def receiving (u : Ten.Input (Actor s)) (j : Bool) (g : Bool) :=
  u.center.kind = .latent ∧
    (if g then (growAt s < (u.side (!j)).age.val ∧ (u.side (!j)).age.val ≤ stopAt s) ∧
      (u.side (!j)).growing j = true else extension s (u.side (!j)).age.val)

/-- The actual age assigned by either extension acceptance
is at most the adjusted expansion cutoff. -/
theorem receiving.cap (b : funded s) {u : Ten.Input (Actor s)} {j g : Bool}
    (e : receiving u j g) : (u.side (!j)).age.val ≤ stopAt s := by
  cases g
  · exact (show extension s (u.side (!j)).age.val from e.2).2.trans b.retrieved
  exact e.2.1.2

end
end Gacs.Paper.Gap15
