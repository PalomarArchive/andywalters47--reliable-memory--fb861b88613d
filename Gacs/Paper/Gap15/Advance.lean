module

public import Gacs.Paper.Gap15.Derive

/-! G → 15.13 and 15.16–17. Replace the raw move count by a spatial or time exit. Count every opposing refill. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

/-- Look back until either the spatial or the time limit is
reached. The spatial limit uses the same width margin as the
move estimate, now without any cap on unmarked returns. -/
def radius : ℕ := 3*(gapLB paidIsland+2*(healSpan+1)+1)
def splitCharge : ℕ := (radius+healSpan+1)*armCost
def splitDuration (s : Level) : Time := splitCharge*s.high

namespace Boundary
variable {s : Level} {S D : Type} {A : Scene s S D} {n i : ℕ}
    {p : Fields A} {t : Time} {o : ℤ} (b : Boundary p n)

def shift (i : ℕ) := b.x i - b.x 0

/-- At every date along the raw boundary the net progress
bound applies, even if this is an intermediate return that
the final paid walk would skip. -/
theorem progress (h : i ≤ n) (a : t ≤ b.time (i+1)) :
    ∃ k : ℕ, t ≤ b.time 0 + k*s.high ∧
      (k:ℤ) ≤ (b.shift i+healSpan+1)*armCost := by
  obtain ⟨q⟩ := b.stretch h a
  obtain ⟨r,k,l,e,y⟩ := q.paid
  have c : b.shift i = r := by
    apply mul_right_cancel₀ (show (s.B:ℤ) ≠ 0 by exact_mod_cast (limits s).2.1.ne')
    unfold shift
    rw [← e]
    unfold site
    ring
  rw [c]
  exact ⟨k,l,y⟩

/-- Opposing refills cannot erase more than two healing sleeves
with their first free launches, even with arbitrarily many retries.
The second inequality also gives a growing lower bound. -/
theorem clearance (h : i ≤ n) (a : t ≤ b.time (i+1)) (e : Refill A (b.time 0) t o) :
    -(2*((healSpan:ℤ)+1)) ≤ b.shift i-o ∧
    2*b.shift i ≤ 5*(b.shift i-o)+8*((healSpan:ℤ)+1) := by
  obtain ⟨j,r,f,sel⟩ := b.pick b.markedAt i
  obtain ⟨w,l,y,_,_⟩ := b.charge h r sel
  obtain ⟨m,z,_,u,v,d,c⟩ := b.derive (r.1.trans h) f l
  have zt : t ≤ z.time m+(retreatCost (z.edge m):Time)*s.high := by
    rw [d,c]
    exact a.trans y.retreat
  have k := z.width le_rfl zt (u.symm ▸ e)
  have g : z.net m = b.shift i := by rw [Walk.net,c,l.1,r.2.1,v,shift]
  rwa [g] at k

/-- A long enough exposed interval forces the same displacement
as the spatial cutoff. Use time rather than a count of raw moves. -/
theorem late (h : i ≤ n) (a : b.time 0+splitDuration s ≤ b.time (i+1)) :
    (radius:ℤ) ≤ b.shift i := by
  obtain ⟨k,e,g⟩ := b.progress h (le_refl (b.time (i+1)))
  have pos := (limits s).2.2.1.trans_le (limits s).2.2.2.1
  have l : splitCharge ≤ k :=
    Nat.cast_le.mp ((mul_le_mul_iff_left₀ pos).mp (le_of_add_le_add_left (a.trans e)))
  have r : (splitCharge:ℤ) ≤ (k:ℤ) := by exact_mod_cast l
  unfold splitCharge at r
  push_cast at r
  have p : (0:ℤ) < armCost := by exact_mod_cast (show 0 < armCost by decide)
  exact le_of_add_le_add_right (le_of_add_le_add_right
    ((mul_le_mul_iff_left₀ p).mp (r.trans g)))

/-- On leaving the backward search rectangle through either
the time or spatial boundary, the measured width exceeds the
15.16 threshold. Occupancy of the swept sites is separate. -/
theorem wide (h : i ≤ n)
    (stop : (radius:ℤ) ≤ b.shift i ∨ b.time 0+splitDuration s ≤ b.time (i+1))
    (e : Refill A (b.time 0) (b.time (i+1)) o) :
    (gapLB paidIsland:ℤ)+1 ≤ b.shift i-o := by
  have v := stop.elim id (b.late h)
  have w := (b.clearance h le_rfl e).2
  norm_num [radius,gapLB,paidIsland,islandSize,healSpan,delta] at v w ⊢
  omega

end Boundary

end
end Gacs.Paper.Gap15
