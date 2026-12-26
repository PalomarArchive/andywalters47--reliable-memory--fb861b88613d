module

public import Gacs.Paper.Gap15.PricePath

/-! G, §§15.16–17. A quantitative two-sided opening theorem for an explicit assignment timing condition. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Fields A}
    {n : ℕ} {b : Boundary p n}
variable {x : ℤ} {u v t : Time} {m i : ℕ} {d : Protocol p}
namespace Boundary

variable {q j : ℕ}

/-- One allowance for central direction reversals, one for
a final paid arm and j already erased arms. -/
def offsetOf (j : ℕ) := (j+2)*healSpan

/-- Quantitative criteria on an arbitrary 14.22 delay. -/
structure Enough (q j : ℕ) : Prop where
  time : 3*splitCharge < 2*((j+1)*q)
  room : gapLB paidIsland+1+offsetOf j ≤ radius

/-- A sufficient delay unrelated to the absolute size of the
colony. The instantaneous assignment is not claimed to fail
the gap lemma merely because it fails this timing criterion. -/
theorem paidTiming : Enough (healSpan*growDelay) 11 := by
  constructor <;> decide

/-- Compare the sum of the actual lower dwell intervals to
the exit deadline using the level's two-sided clock bound. -/
theorem Enough.cap (e : Enough q j) (h : b.Exit 0)
    (m₀ : b.time 0+(m:Time)*(q*s.low) ≤ b.endTime) : m ≤ j := by
  have u : (m:Time)*(q*s.low) ≤ (splitCharge:Time)*s.high :=
    le_of_add_le_add_left (m₀.trans h.limit)
  by_contra! large
  have bound : 3*splitCharge < 2*(m*q) :=
    e.time.trans_le (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right q large))
  have a : (3:Time)*splitCharge < 2*(m*q:Time) := by exact_mod_cast bound
  have lo : (0:Time) < s.low := (limits s).2.2.1
  have y := mul_lt_mul_of_pos_right a lo
  apply y.not_ge
  have ratio := (limits s).2.2.2.2
  calc
    2*((m:Time)*q)*s.low = 2*((m:Time)*(q*s.low)) := by ring
    _ ≤ 2*((splitCharge:Time)*s.high) := by gcongr
    _ = (splitCharge:Time)*(2*s.high) := by ring
    _ ≤ (splitCharge:Time)*(3*s.low) := by gcongr
    _ = 3*(splitCharge:Time)*s.low := by ring

/-- Distance reserved for j erased arms in physical coordinates. -/
theorem trimWidth (b : Boundary p n) (j : ℕ) :
    (b.strip (offsetOf j)).l =
      (b.strip healSpan).l+(j:ℤ)*armLength s+armLength s := by
  simp only [strip,offsetOf,armLength,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  ring

/-- A paid member at the current cut is bounded by the
exact spatial allowance, even after earlier reversals. -/
theorem Enough.member (enough : Enough q j) (d : Protocol p) (c : b.Observations)
    (clock : ClearClock p q)
    (start : b.baseHere 0+(center s-(delta:ℤ))*s.B ≤ b.site 0)
    (l : inside (b.strip 0) x) (fit : fitsRight A (b.strip 0) ⟨x,b.endTime⟩)
    (mem : (atCell A ⟨x,b.endTime⟩).kind = .member)
    (loc : inside (b.strip healSpan) x) : x ≤ (b.strip (offsetOf j)).l := by
  have h := c.exit
  have occ : b.occupiedAt x b.endTime :=
    ⟨n,le_rfl,⟨l,fits_aligned A fit⟩,b.ordered _ le_rfl,le_rfl⟩
  obtain ⟨k,paid,u₀⟩ := c.distance d clock start loc occ
    ⟨fit,mem⟩ (within_split h.limit)
  have le : k ≤ j := Enough.cap enough h paid
  have cap : (k:ℤ)*armLength s ≤ (j:ℤ)*armLength s :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast le)
      (by unfold armLength; positivity)
  rw [trimWidth]
  exact (anchor_bounds p ⟨x,b.endTime⟩).2.trans
    (add_le_add_left (u₀.trans (add_le_add_right cap _)) _)

/-- The arm budget actually opens a bad gap. The two cut
positions, straddling cells and arbitrary retries all use the
same argument. The only timing premise added to the local
rules is Enough. There is no opposing path, support restriction
on opposing parents, or exclusion of late contacts. -/
theorem opening_of_timing (d : Protocol p) (c : b.Observations)
    (path : b.Moving) (clock : ClearClock p q) (enough : Enough q j) :
    Opening A (b.strip (offsetOf j)) b.endTime (stopAt s + splitYears) := by
  have h := c.exit
  have test := h.test n le_rfl
  have first : b.site 0 ≤ (b.strip (offsetOf j)).l := by simp [strip]; positivity
  have margin : (b.strip healSpan).l ≤ (b.strip (offsetOf j)).l := by
    rw [trimWidth]
    have z : 0 ≤ armLength s := by unfold armLength; positivity
    have u₀ : 0 ≤ (j:ℤ)*armLength s := mul_nonneg (by positivity) z
    omega
  have l₀ : (b.strip 0).l ≤ (b.strip (offsetOf j)).l := by simpa [strip] using first
  have u := h.endPoint.elim id (fun w => b.late le_rfl w)
  have wide : (gapLB paidIsland:ℤ)+1 ≤ b.shift n-(offsetOf j:ℤ) := by
    rw [le_sub_iff_add_le]
    have room : (gapLB paidIsland:ℤ)+1+(offsetOf j:ℤ) ≤ (radius:ℤ) := by exact_mod_cast enough.room
    exact room.trans u
  obtain ⟨a,z⟩ := b.size wide
  have inside' := (inside_origin (A := A) (G := b.strip (offsetOf j)) (t := b.endTime)
    h.inner (h.start.trans first)).2
  refine ⟨by rw [test.width]; exact a,by rw [test.width]; exact z,inside',?_⟩
  intro x loc fit alive
  have last : x < b.site n := loc.2
  have l : inside (b.strip 0) x := ⟨l₀.trans_lt loc.1,last⟩
  rcases occupants d h path c.rival l fit alive with w|mem
  · exact w
  have start : b.baseHere 0+(center s-(delta:ℤ))*s.B ≤ b.site 0 := by
    by_contra! e
    have k₀ := ((openLeft d h path c.rival e).age x l fit alive).1
    rw [mem] at k₀; contradiction
  exact False.elim (loc.1.not_ge (enough.member d c clock start l fit mem
    ⟨margin.trans_lt loc.1,last⟩))

end Boundary

end
end Gacs.Paper.Gap15
