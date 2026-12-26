module

public import Barrier21.Step

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Barrier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Gap15 Seventeen Seventeen.Locus
open Stage Stage.Doom WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open Damage
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {o x X y : ℤ} {s : Level}
    {a b c d h l p q r t u v w z : Time} {m n i k : ℕ} {e : j.New} {D : Bool}

def stepDay (s : Level) (b : Time) (n : ℕ) :=
  b+100*s.high+(n:Time)*(3200300*s.high)

theorem Collapse.missing (h₀ : Collapse j o c r v l b)
    (D : Bool) (n : ℕ) (bound : n ≤ 256)
    (site : k < j.s.Q) (place : (k:ℤ) = Twelve.center j.s-(n:ℤ)*sign D)
    (low : stepDay j.s b n ≤ t) (high : t ≤ spreadEnd j.s b) :
    ¬belonging j.A o (Nineteen.place j.s o k) t := by
  induction n generalizing k t with
  | zero =>
    have center : k = j.s.Q/2 := by simp only [Nat.cast_zero,zero_mul,sub_zero,Twelve.center] at place;omega
    subst k
    have time : b+j.s.high ≤ t := le_trans
      (add_le_add_right (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 100)) _)
      (le_self_add.trans low)
    exact h₀.paid.1.hole time high h₀.paid.2
  | succ n ih =>
    intro here
    have size := stockWidth j
    let m := (Twelve.center j.s-(n:ℤ)*sign D).toNat
    have shape : (m:ℤ) = Twelve.center j.s-(n:ℤ)*sign D ∧ m < j.s.Q ∧
        (if D then k+1 < j.s.Q else 0 < k) ∧ (m:ℤ) = (k:ℤ)+sign D := by
      unfold m
      cases D <;> simp [Twelve.center,sign] at place ⊢ <;> omega
    have room : stepDay j.s b n + 3200300*j.s.high ≤ t := by
      unfold stepDay at low ⊢
      rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at low
      exact low
    obtain ⟨z,date,mem⟩ := h₀.meeting site shape.2.1 shape.2.2.1 shape.2.2.2
      (le_self_add.trans le_self_add) room high here
    exact ih (by omega) shape.2.1 shape.1 date.1 (date.2.trans (room.trans high)) mem

def corridorBase (s : Level) (o : ℤ) (D : Bool) := o+(Twelve.center s-256*sign D)*s.B

theorem corridor_site (j : MachineStage g) (o : ℤ) (D : Bool) (small : i ≤ 120) :
    ∃ k < j.s.Q, (k:ℤ) = Twelve.center j.s-((256-i:ℕ):ℤ)*sign D ∧
      (corridor j.s o D).place i = Nineteen.place j.s o k := by
  have size := stockWidth j
  let k := (Twelve.center j.s-((256-i:ℕ):ℤ)*sign D).toNat
  have shape : k < j.s.Q ∧ (k:ℤ) = Twelve.center j.s-((256-i:ℕ):ℤ)*sign D := by
    unfold k
    cases D <;> simp [Twelve.center,sign] <;> omega
  refine ⟨k,shape.1,shape.2,?_⟩
  simp only [corridor,Locus.ray,Nineteen.place,shape.2,Nat.cast_sub (by omega : i ≤ 256),Nat.cast_ofNat]
  ring

theorem corridor_sector (j : MachineStage g) (o : ℤ) (D : Bool) :
    sector j.s o (corridorBase j.s o D) D := by
  have size := stockWidth j
  refine ⟨Twelve.center j.s-256*sign D,rfl,?_⟩
  cases D <;> simp [innerAddr,Twelve.center,sign] <;> omega

def ClearSide (j : MachineStage g) (o X : ℤ) (D : Bool) : Prop :=
  ∀ k ≤ 120, 30*(j.s.B:ℤ) ≤ |X-(corridor j.s o D).place k|

theorem corridor_far (j : MachineStage g) (o X : ℤ) : ∃ D, ClearSide j o X D := by
  have calcDist (i : ℕ) (small : i ≤ 120) :
      (i:ℤ)*j.s.B ≤ (120:ℤ)*j.s.B :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  rcases le_total X (o+Twelve.center j.s*j.s.B) with left|right
  · refine ⟨false,?_⟩
    intro k on
    refine le_trans ?_ (neg_le_abs _)
    simp [corridor,Locus.ray,sign]
    linarith only [left,calcDist k on,Int.natCast_nonneg j.s.B]
  refine ⟨true,?_⟩
  intro k on
  refine le_trans ?_ (le_abs_self _)
  simp [corridor,Locus.ray,sign]
  linarith only [right,calcDist k on,Int.natCast_nonneg j.s.B]

theorem Collapse.flank (h₀ : Collapse j o c r v l b)
    (D : Bool) (lo : b+1000000000*j.s.high < t)
    (hi : t ≤ b+1000000000*j.s.high+4000000000*j.s.high) :
    ¬belonging j.A o (corridorBase j.s o D) t := by
  obtain ⟨k,on,site,eq⟩ := corridor_site (i:=0) j o D (by decide)
  have base : corridorBase j.s o D = Nineteen.place j.s o k := by
    simpa only [corridorBase,corridor,Locus.ray,Nat.cast_zero,zero_mul,add_zero] using eq
  rw [base]
  have pos := positive j.s
  refine h₀.missing D 256 le_rfl on site ?_ ?_
  · unfold stepDay
    rify at pos lo ⊢;linarith only [pos,lo]
  unfold spreadEnd
  rify at pos hi ⊢;linarith only [pos,hi]

end
end Gacs.Paper.Frontier.Cradle.Glass.Barrier
