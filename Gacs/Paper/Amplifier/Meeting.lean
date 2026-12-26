module

public import Gacs.Paper.Amplifier.Long

/-! Consumer E, the two-arm witness of
Lemma 21.8. A gap strictly shorter than B
gives actual contact with the lower tile.
Control after that encounter uses 21.3
on just that tile. -/

@[expose] public section

namespace Gacs.Paper.SelfOrg

open MeasureTheory Eleven
open scoped Classical ENNReal
noncomputable section

variable {b : Bottom} (o : Orbit b) (w : Sample b) (n : ℕ) (x : ℤ) (a : ℕ)

def due (f : Layout) (n a : ℕ) := a+upper f.R (n+1)
def downArea (f : Layout) (n : ℕ) (x y : ℤ) := 2*|y-x| ≤ trickleReach f n

def downward := quiet w n x (due b.plan n a+3*upper b.plan.R (n+1)) (trickleReach b.plan n)
  ((Twelve.span₀+10)*upper b.plan.R (n+1))

def meeting (q : Time) :=
  ∃ l r i j, l ≤ x ∧ x ≤ r ∧ r-l < 2*(B b.plan.R n:ℤ) ∧
    see (shown o) n w l q = some i ∧ see (shown o) n w r q = some j

def roomBefore (f : Layout) (n a : ℕ) (q : Time) :=
  (a:Time) ≤ q+(Twelve.span₀+3:Time)*upper f.R (n+1)

/-- If two occupied bases bracket the
start of the tile with less than a body
of empty space, one overlaps the tile. -/
theorem meeting_contact {q : Time} (g : meeting o w n x q) :
    touches (shown o) w n x q := by
  obtain ⟨l,r,i,j,z,t,d,k,p⟩ := g
  by_cases h : x-l < (B b.plan.R n:ℤ)
  · exact ⟨l,i,by rw [across,abs_lt]; omega,k⟩
  exact ⟨r,j,by rw [across,abs_lt]; omega,p⟩

/-- A meeting with the earlier contact
window inside the charged transfer interval
can be followed using just the lower
damage tests already paid by B. -/
theorem after_meeting {q : Time} (z : roomBefore b.plan n a q)
    (g : downward w n x a) :
    safe w n x q (due b.plan n a) (9*B b.plan.R n) := by
  intro y p r v t
  have b₀ : 23*B b.plan.R n ≤ B b.plan.R (n+1) := (step b.plan.large n).bigW
  have te' : 23*(upper b.plan.R n:ℝ) ≤ upper b.plan.R (n+1) := (step b.plan.large n).bigH
  refine g y (by unfold trickleReach; omega) r ?_ ?_
  · rw [← NNReal.coe_le_coe] at v ⊢
    push_cast at v ⊢
    linarith
  unfold roomBefore at z
  unfold look at t
  unfold due
  rw [← NNReal.coe_lt_coe] at t ⊢
  rw [← NNReal.coe_le_coe] at z
  norm_num [Twelve.span₀] at t z ⊢
  linarith [Nat.cast_nonneg (α := ℝ) (upper b.plan.R n)]

def crossed :=
  ∃ q, q ≤ (due b.plan n a:Time) ∧ roomBefore b.plan n a q ∧ meeting o w n x q

/-- Control obtained where the arms meet
continues to the required observation,
without needing a cone of radius one
lower body per tick outside the strip. -/
theorem reached (h : markedHistory o n w) (p : replenish (shown o) w n)
    (e : downward w n x a) (g : crossed o w n x a) :
    control (shown o) w n x (due b.plan n a) := by
  obtain ⟨q,k,z,b₀⟩ := g
  exact persistent w n o h p k (after_meeting w n x a z e)
    (occupied_controls _ _ _ _ (meeting_contact o w n x b₀))

end
end Gacs.Paper.SelfOrg
