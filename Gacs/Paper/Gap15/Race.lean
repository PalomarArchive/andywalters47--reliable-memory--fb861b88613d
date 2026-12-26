module

public import Gacs.Paper.Gap15.Opposition

/-! G → 15.12(2) and 15.16. Compare the two actual clocks and obtain the paid size of the swept interval. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {n : ℕ}

/-- Even giving away the first call, full opposing launches
are slower than the charged retreat at the largest allowed ratio. -/
theorem launch_bound {i k : ℕ}
    (e : i*((growDelay-1:ℕ)*s.low) ≤ (k:Time)*s.high) :
    5*i*armCost ≤ 3*k := by
  have p := (limits s).2.2.1
  have r := (limits s).2.2.2.2
  have t : 2*((i:Time)*((growDelay-1:ℕ)*s.low)) ≤ 3*(k*s.low) :=
    (mul_le_mul_of_nonneg_left e zero_le).trans (by
      convert mul_le_mul_of_nonneg_left r (zero_le : (0:Time) ≤ k) using 1 <;> ring)
  have q : ((2*i*(growDelay-1):ℕ):Time)*s.low ≤ ((3*k:ℕ):Time)*s.low := by
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    convert t using 1 <;> ring
  have u : 2*i*(growDelay-1) ≤ 3*k := Nat.cast_le.mp ((mul_le_mul_iff_left₀ p).mp q)
  have h : 5*armCost ≤ 2*(growDelay-1) := by decide
  refine le_trans ?_ u
  convert Nat.mul_le_mul_right i h using 1 <;> ring

variable (z : Walk A n) {t : Time} {o : ℤ}

/-- The two edges can be followed for any common prefix.
All elapsed time is charged, even while the last call is pending.
The same integer pays for the retreat and bounds opposing refills. -/
theorem Walk.race {i : ℕ} (l : i ≤ n)
    (r : t ≤ z.time i+(retreatCost (z.edge i):Time)*s.high)
    (e : Refill A (z.time 0) t o) :
    ∃ k : ℕ, t ≤ z.time 0+(k:Time)*s.high ∧
      (k:ℤ) ≤ (z.net i+(healSpan:ℤ)+1)*armCost ∧
      5*(o-(healSpan:ℤ)-1)*armCost ≤ 3*(k:ℤ) := by
  obtain ⟨k,p,d⟩ := z.timed _ l t r
  obtain ⟨j,u,q⟩ := e.cost
  have m := launch_bound (le_of_add_le_add_left (u.trans p))
  refine ⟨k,p,d,?_⟩
  norm_num [armCost,outCost,returnCost,markDelay,p₂,p₀,delta,healSpan] at q m ⊢
  omega

/-- The competing edge cannot close more than a fixed collar
of a running gap, no matter how many failed arms are encountered. -/
theorem Walk.width {i : ℕ} (l : i ≤ n)
    (r : t ≤ z.time i+(retreatCost (z.edge i):Time)*s.high)
    (e : Refill A (z.time 0) t o) :
    -(2*((healSpan:ℤ)+1)) ≤ z.net i-o ∧
    2*z.net i ≤ 5*(z.net i-o)+8*((healSpan:ℤ)+1) := by
  obtain ⟨k,_,d,m⟩ := z.race l r e
  norm_num [armCost,outCost,returnCost,markDelay,p₂,p₀,delta,healSpan] at d m ⊢
  constructor <;> omega

def openingMoves := turns*(3*(gapLB paidIsland+2*(healSpan+1)+1))

/-- The paid replacement for the move count in 15.16. The lower
bound remains valid with many opposing growth steps. -/
theorem Walk.opens (l : openingMoves ≤ n) (e : Refill A (z.time 0) (z.time n) o) :
    (gapLB paidIsland:ℤ)+1 ≤ z.net n-o := by
  have w := (z.width le_rfl le_self_add e).2
  have m := z.moves n le_rfl
  norm_num [openingMoves,turns,gapLB,paidIsland,islandSize,healSpan,delta] at w m l ⊢
  omega

end
end Gacs.Paper.Gap15
