module

public import Ports.Spelled
public import Ports.Stays

/-! CLAUDE_1, 24 December 2026. §§16.4, 18.3, 20.2. **One mask for two neighbouring colonies.** The code uses the first
two elevenths of a colony. The single strike of a period cannot come near the used cells of two colonies at once, so
the pair of symbols at the edge and one more pair cover it in both. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Curtain
noncomputable section
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
open Gacs.Paper.Uniform Live Live.Parity Live.Parity.Height
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {p q : j.RecoveryWindow} {k l : ℕ} {scar : Fin 2 → ℕ}

theorem wideQ (j : Stage (Assembly.receiver.design g) g.val) : 100000000000 ≤ j.s.Q := by
  have room := (by decide : 100000000000 ≤ Lift21.wideEnough).trans (Ribbon.receiver305 g).margins.smallGap
  exact room.trans (Nat.le_of_dvd (by have := (stages j.s).1;omega) (dvd_pow_self _ (by omega : j.s.n+2 ≠ 0)))

/-- Every column outside the mask has a clean cone for the whole window. -/
def Covers (e : j.RecoveryWindow) (scar : Fin 2 → ℕ) : Prop :=
  scar 0 = 0 ∧ ∀ p, Twenty.outside scar p → p < checks j.s + 8 → ∀ bit, bit < 54*j.s.P →
    inside j.s (54*j.s.P*p+bit) radius ∧ j.cleanStrip e.y (54*j.s.P*p+bit) radius e.u e.v

/-- Damage near a used column. -/
def touched (e : j.RecoveryWindow) (k : ℕ) := 5*k ≤ j.s.Q ∧ bad e k

theorem hit_of (e : j.RecoveryWindow) (b : bad e k) :
    ∃ z t, hitAt j.s j.L j.h e.y e.a false z t ∧ |z-Nineteen.place j.s e.y k| ≤ 9*(j.s.B:ℤ) := by
  obtain ⟨on,t,date,no⟩ := b
  by_contra none
  push Not at none
  refine no (e.pitch_test on (date.1.trans le_self_add) date.2 ?_)
  intro z w hit near _ _
  have far := none z w hit
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  omega

/-- Two rows in the reach of one wide guard, at most four bodies apart, are not both damaged near used columns. -/
theorem not_both {x : ℤ} {a : Time} (wide : Twenty.guarded j.r j.h x a true) (ap : p.a = a) (aq : q.a = a)
    (np : |p.y-x| ≤ 2*(j.s.next.B:ℤ)) (nq : |q.y-x| ≤ 2*(j.s.next.B:ℤ)) (apart : (j.s.next.B:ℤ) ≤ |q.y-p.y|)
    (one : touched p k) (two : touched q l) : False := by
  obtain ⟨y,t,hy,cy⟩ := hit_of p one.2
  obtain ⟨z,u,hz,cz⟩ := hit_of q two.2
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have big : (100000000000:ℤ)*j.s.B ≤ j.s.next.B := by
    rw [show (j.s.next.B:ℤ) = (j.s.Q:ℤ)*j.s.B by exact_mod_cast (limits j.s).1]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast wideQ j) pos.le
  have low {n : ℕ} (h : 5*n ≤ j.s.Q) : 0 ≤ (n:ℤ)*j.s.B ∧ 5*((n:ℤ)*j.s.B) ≤ j.s.next.B := by
    refine ⟨mul_nonneg (Int.natCast_nonneg _) pos.le,?_⟩
    rw [show (j.s.next.B:ℤ) = (j.s.Q:ℤ)*j.s.B by exact_mod_cast (limits j.s).1,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) pos.le
  have kb := low one.1
  have lb := low two.1
  unfold Nineteen.place at cy cz
  rw [abs_le] at cy cz np nq
  have iy := Ten.in_I.mp hy.1
  have iz := Ten.in_I.mp hz.1
  simp only [Bool.false_eq_true,ite_false] at iy iz
  have hy' : hitAt j.s j.L j.h x a true y t := by
    refine ⟨Ten.in_I.mpr ?_,ap ▸ hy.2⟩
    simp only [ite_true]
    omega
  have hz' : hitAt j.s j.L j.h x a true z u := by
    refine ⟨Ten.in_I.mpr ?_,aq ▸ hz.2⟩
    simp only [ite_true]
    omega
  have short : 10*|y-z| < 44*(j.s.next.B:ℤ) := by
    have : 10*|y-z| ≤ 43*(j.s.next.B:ℤ) := by
      rcases abs_cases (y-z) with c|c <;> omega
    have : (0:ℤ) < j.s.next.B := by omega
    omega
  have close := (grouped_grip j.r j.h wide hy' hz' short).1
  change |y-z| < 11*(j.s.B:ℤ)+2*((j.s.B:ℤ)/10)-(j.s.B:ℤ)/2 at close
  rw [abs_lt] at close
  rcases le_total 0 (q.y-p.y) with s|s
  · rw [abs_of_nonneg s] at apart
    omega
  rw [abs_of_nonpos s] at apart
  omega

/-- One pair at the edge, and one for a stretch of at most sixty columns, cover all damage to used columns. -/
theorem covers_of {e : j.RecoveryWindow} {z : ℕ} (all : ∀ k, touched e k → z ≤ k ∧ k ≤ z+59) :
    Covers e (fun n => if n = 0 then 0 else (z-radius)/(54*j.s.P)) := by
  let A := Ribbon.receiver305 g
  let W := 54*j.s.P
  have sz : 2*radius + 60 ≤ W := size A.scale A.margins.smallGap
  have pos : 0 < W := by omega
  have usd : 11*((checks j.s + 8)*W) ≤ 2*j.s.Q := Recover.packed j.s A.scale A.width
  have huge : 100000000000 ≤ j.s.Q := wideQ j
  refine ⟨rfl,?_⟩
  intro p away hp bit hbit
  change bit < W at hbit
  have far : 2 ≤ p := by
    have left : ¬(0 ≤ p ∧ p < 0+2) := away 0
    omega
  have low := Nat.mul_le_mul_left W far
  have high := Nat.mul_le_mul_right W (show p+1 ≤ checks j.s+8 from hp)
  rw [Nat.mul_two] at low
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm p] at high
  have rad : radius = 1000000063 := rfl
  have mid : inside j.s (W*p+bit) radius := by
    unfold Stage.inside
    omega
  refine ⟨mid,?_⟩
  intro k near w date
  by_contra badAt
  have x : around (W*p+bit) radius k := near
  unfold Stage.around at x
  obtain ⟨start,stop⟩ := all k ⟨by omega,(around.inner mid near).2.trans' (Nat.lt_succ_self k),w,date,badAt⟩
  apply away 1
  change (z-radius)/W ≤ p ∧ p < (z-radius)/W+2
  exact pair pos hbit (by omega) (by omega)

/-- **One mask covers the strike in a colony and both its neighbours.** -/
theorem one_mask {x : ℤ} {a : Time} (wide : Twenty.guarded j.r j.h x a true) (w : Fin 3 → j.RecoveryWindow)
    (same : ∀ n, (w n).a = a) (near : ∀ n, |(w n).y-x| ≤ 2*(j.s.next.B:ℤ))
    (apart : ∀ m n, m ≠ n → (j.s.next.B:ℤ) ≤ |(w n).y-(w m).y|) :
    ∃ scar, ∀ n, Covers (w n) scar := by
  by_cases h : ∃ m k, touched (w m) k
  · obtain ⟨m,k,hk⟩ := h
    obtain ⟨z,hz⟩ := cover (w m)
    refine ⟨_,fun n => covers_of (z:=z) fun l hl => ?_⟩
    by_cases eq : m = n
    · subst eq; exact hz l hl.2
    exact (not_both wide (same m) (same n) (near m) (near n) (apart m n eq) hk hl).elim
  exact ⟨_,fun n => covers_of (z:=0) fun l hl => (h ⟨n,l,hl⟩).elim⟩

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Curtain
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Curtain.one_mask
