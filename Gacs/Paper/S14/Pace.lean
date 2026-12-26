module

public import Gacs.Paper.S14.Edge

/-! The delay on Grow.passive, the separation used
in (15.12), and the available time in 16.5. Test the
two numerical demands without asserting reachability
of the successful growth path. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)

variable {s : Level} (u : Input (Actor s)) (j g : Bool)

/-- Even when the body tests all succeed, the first
animation opportunity from a full Grow.passive timer
under continuous invocation is exactly call p₃. -/
theorem first_growth (p : passive u j g) (e : passiveTest u j g)
    (a : adapt u (!j) = .animate) {n : ℕ} (b : n < p₃) :
    (passiveOrder u j g (continuous p₃ n)).1 = .animate ↔ n+1 = p₃ := by
  rw [called]
  have c := first_action b
  rw [fires] at c
  simp [p,e,a,c]

/-- With an interrupted call the timer reloads.
Whether the body will eventually succeed is separate. -/
theorem stopped_growth (p : ¬passive u j g) (w : Counter p₃) :
    passiveOrder u j g w = (.none,loaded p₃) := by
  simp [passiveOrder,p,waitStep]

/-- A sequence of Q newly added positions separated
as in (15.12) needs the time for Q−1 such spacings,
even if its first addition costs nothing. -/
theorem spacings (t : ℕ → Time) {n : ℕ} {l : Time}
    (p : ∀ i < n, t i+p₃*l ≤ t (i+1)) : t 0 + n*(p₃*l) ≤ t n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
    exact (add_le_add_left (ih (fun i a => p _ (by omega))) _).trans (p n (by omega))

/-- For our current constants, at 210 or more
cells, even using all 13Q terminal age steps in
the upper time bound of 16.5 gives too little time
for Q additions separated by the p₃ delay. -/
theorem growth_short (s : Level) {n : ℕ} (bound : n ≤ s.U-s.growing) :
    (4:Time)*(n+6*s.Q)*p₁*s.high < (s.Q-1:ℕ)*(p₃*s.low) := by
  obtain ⟨_,_,pos,_,rate⟩ := limits s
  have q := (stages s).1
  have upper : n ≤ 13*s.Q := by
    unfold Level.U Level.stop at bound; omega
  have d : 4*(n+6*s.Q)*p₁*3 < (s.Q-1)*p₃*2 := by
    norm_num [p₁,p₃,p₂,p₀,healSpan,delta]; omega
  have f : (4:Time)*(n+6*s.Q)*p₁*3 < (s.Q-1:ℕ)*(p₃:Time)*2 := by exact_mod_cast d
  apply lt_of_mul_lt_mul_left _ (by norm_num : (0:Time) ≤ 2)
  calc
    _ = 4*(n+6*(s.Q:Time))*p₁*(2*s.high) := by ring
    _ ≤ 4*(n+6*(s.Q:Time))*p₁*(3*s.low) :=
      mul_le_mul_of_nonneg_left rate zero_le
    _ = 4*(n+6*(s.Q:Time))*p₁*3*s.low := by ring
    _ < (s.Q-1:ℕ)*(p₃:Time)*2*s.low := mul_lt_mul_of_pos_right f pos
    _ = _ := by ring

/-- Hence the literal terminal length, the upper
estimate from 16.5 and the p₃ separation cannot
all apply to the same successful traversal. -/
theorem no_traversal (s : Level) (t : ℕ → Time)
    (delay : ∀ i < s.Q-1, t i+p₃*s.low ≤ t (i+1))
    {n : ℕ} (bound : n ≤ s.U-s.growing)
    (deadline : t (s.Q-1) ≤ t 0+4*(n+6*(s.Q:Time))*p₁*s.high) : False := by
  exact (add_lt_add_right (growth_short s bound) (t 0)).not_ge
    ((spacings t delay).trans deadline)

end
end Gacs.Paper.Fourteen
