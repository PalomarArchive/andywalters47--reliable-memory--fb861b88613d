module

public import Gacs.Paper.S20.Retrieve

/-! G → F. The single-slice timing induction of §18.1 for use on the receipt tracks in §19.4. -/

@[expose] public section

namespace Gacs.Paper.Frontier

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

variable {s : Level}

/-- A space-time log for a single oriented track. `seen m d t`
means that by t the word of the sender d positions from the
leading edge has advanced at least m hops. In the reflected
orientation "leading" is the left end. -/
structure Rail where
  start : Time
  read : Time
  hops : ℕ
  tail : ℕ
  seen : ℕ → ℕ → Time → Prop

def due (s : Level) (l : Rail) (n : ℕ) := l.start + 2*s.high*n

/-- The local input to the induction on p.177, for a single
slice. Handoff needs both the preceding copy and, except at
the edge, clearance from the next sender. It is needed only
inside this route and while protected. -/
structure Moves (s : Level) (l : Rail) : Prop where
  launch : ∀ d ≤ l.tail, l.seen 0 d l.start
  held : ∀ m d t u, t ≤ u → u ≤ l.read → l.seen m d t → l.seen m d u
  relay : ∀ m d t, m < l.hops → d ≤ l.tail → l.start ≤ t → t+2*s.high ≤ l.read →
    l.seen m d t → (0 < d → l.seen (m+1) (d-1) t) →
    l.seen (m+1) d (t+2*s.high)

variable {l : Rail}

theorem due_mono {n k : ℕ} (h : n ≤ k) : due s l n ≤ due s l k := by
  unfold due
  gcongr

/-- Lemma 18.1, the timing induction. The relay bound of
two upper periods and the availability of a single clean track
are hypotheses, not asserted properties of the controller. -/
theorem Moves.at_deadline (z : Moves s l) (m d : ℕ)
    (p : m ≤ l.hops) (q : d ≤ l.tail) (b : due s l (m+2*d) ≤ l.read) :
    l.seen m d (due s l (m+2*d)) := by
  have lo (n : ℕ) : l.start ≤ due s l n := le_add_of_nonneg_right zero_le
  cases m with
  | zero => exact z.held _ _ _ _ (lo _) b (z.launch _ q)
  | succ m =>
    have e : due s l (m+1+2*d) = due s l (m+2*d)+2*s.high := by
      unfold due
      push_cast
      ring
    have r : due s l (m+2*d) ≤ l.read := (due_mono (by omega : m+2*d ≤ m+1+2*d)).trans b
    rw [e] at b ⊢
    apply z.relay _ _ _ p q (lo _) b
    · exact z.at_deadline m d (by omega) q r
    intro h
    have j : due s l (m+1+2*(d-1)) ≤ due s l (m+2*d) := due_mono (by omega)
    exact z.held _ _ _ _ j r (z.at_deadline (m+1) (d-1) p (by omega) (j.trans r))
termination_by m + 2*d
decreasing_by all_goals omega

/-- A receive at or after the deadline sees the final hop. -/
theorem Moves.arrived (z : Moves s l) (b : due s l (l.hops+2*l.tail) ≤ l.read) :
    l.seen l.hops l.tail l.read :=
  z.held _ _ _ _ b le_rfl (z.at_deadline _ _ le_rfl le_rfl b)

end
end Gacs.Paper.Frontier
