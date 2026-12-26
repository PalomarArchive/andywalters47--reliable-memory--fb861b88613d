module

public import Cross22.Pin

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Cross
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier Damage
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c l : Time} {dye : Bool}


variable {e : j.New} {d s : Time} {scar : Fin 2 → ℕ}
open Stage.Doom

open Spine Spine.Passage Spine.Passage.Chain

variable {E : Time} {D : Bool} {m : ℕ}


open Shoulder (Pick)
open Cradle.Glass.Reach (Before StockEnd)

theorem pitchDistance (j : MachineStage g) (o : ℤ) (i k : ℕ) :
    |pitch j o i-pitch j o k| = |(i:ℤ)-k| * (j.s.B:ℤ) := by
  change |o+(i:ℤ)*j.s.B-(o+(k:ℤ)*j.s.B)| = _
  rw [add_sub_add_left_eq_sub,←sub_mul,abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]

theorem pitchNear (j : MachineStage g) (o : ℤ) (i k m : ℕ) :
    |pitch j o i-pitch j o k| ≤ (m:ℤ)*j.s.B ↔ i ≤ k+m ∧ k ≤ i+m := by
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  rw [pitchDistance,mul_le_mul_iff_left₀ pos,abs_le]
  omega

/-- Project to the allowed interval, then use one of two sites exactly
twice the exclusion radius apart. -/
theorem choose (j : MachineStage g) (o X : ℤ) (i L R d r : ℕ)
    (room : L+4*r ≤ R) (left : L ≤ i+d) (right : i ≤ R+d) :
    ∃ k, L ≤ k ∧ k ≤ R ∧ (r:ℤ)*j.s.B ≤ |X-pitch j o k| ∧
      k ≤ i+d+2*r ∧ i ≤ k+d+2*r := by
  let h := max L (min i R)
  have range : L ≤ h ∧ h ≤ R ∧ h ≤ i+d ∧ i ≤ h+d := by
    unfold h
    omega
  by_cases far : (r:ℤ)*j.s.B ≤ |X-pitch j o h|
  · exact ⟨h,range.1,range.2.1,far,by omega,by omega⟩
  obtain ⟨k,lo,hi,dist⟩ : ∃ k, L ≤ k ∧ k ≤ R ∧ (k+2*r=h ∨ h+2*r=k) := by
    by_cases ok : h+2*r ≤ R
    · exact ⟨h+2*r,by omega,ok,.inr rfl⟩
    exact ⟨h-2*r,by omega,by omega,.inl (by omega)⟩
  have price : |pitch j o k-pitch j o h| = 2*((r:ℤ)*j.s.B) := by
    rw [pitchDistance,←mul_assoc]
    have eq : |(k:ℤ)-h| = 2*(r:ℤ) := by
      rcases dist with l|l
      · rw [abs_of_nonpos (by omega)]
        omega
      rw [abs_of_nonneg (by omega)]
      omega
    rw [eq]
  have tri := abs_sub_le (pitch j o k) X (pitch j o h)
  rw [abs_sub_comm _ X,price] at tri
  exact ⟨k,lo,hi,by omega,by omega,by omega⟩

theorem broad (j : MachineStage g) (o X : ℤ) (site : i < j.s.Q) :
    ∃ k, Dusk.Bulk j.s k ∧ k+2000000 < j.s.Q ∧
      2000000*(j.s.B:ℤ) ≤ |X-pitch j o k| ∧ k ≤ i+10000000 ∧ i ≤ k+10000000 := by
  have width := Debit.broadWidth j
  by_cases half : i ≤ j.s.Q/2
  · obtain ⟨k,lo,hi,far,lt,gt⟩ := choose j o X i 2000000 (j.s.Q/2-2000000) 2000000 2000000
      (by omega) (by omega) (by omega)
    exact ⟨k,by unfold Dusk.Bulk;omega,by omega,far,by omega,by omega⟩
  obtain ⟨k,lo,hi,far,lt,gt⟩ := choose j o X i (j.s.Q/2+2000000) (j.s.Q-2000001) 2000000 2000000
    (by omega) (by omega) (by omega)
  exact ⟨k,by unfold Dusk.Bulk;omega,by omega,far,by omega,by omega⟩

theorem narrow (j : MachineStage g) (o X : ℤ) (side : sector j.s o (pitch j o i) D) :
    ∃ k, Dusk.Bulk j.s k ∧ 500*(j.s.B:ℤ) ≤ |X-pitch j o k| ∧
      k ≤ i+5000 ∧ i ≤ k+5000 ∧
      ∀ h, h ≤ k+200 → k ≤ h+200 → sector j.s o (pitch j o h) D := by
  have width := Debit.broadWidth j
  rw [Reach.atSide] at side
  unfold Twelve.center at side
  cases D
  · simp only [Bool.false_eq_true,ite_false] at side
    obtain ⟨k,lo,hi,far,lt,gt⟩ := choose j o X i (j.s.Q/2+1400) (j.s.Q-1201) 1600 500
      (by omega) (by omega) (by omega)
    refine ⟨k,by unfold Dusk.Bulk;omega,far,by omega,by omega,?_⟩
    intro h low high
    rw [Reach.atSide]
    simp only [Bool.false_eq_true,ite_false,Twelve.center]
    omega
  simp only [ite_true] at side
  obtain ⟨k,lo,hi,far,lt,gt⟩ := choose j o X i 1200 (j.s.Q/2-1400) 1600 500
    (by omega) (by omega) (by omega)
  refine ⟨k,by unfold Dusk.Bulk;omega,far,by omega,by omega,?_⟩
  intro h low high
  rw [Reach.atSide]
  simp only [ite_true,Twelve.center]
  omega

end
end Gacs.Paper.Frontier.Cradle.Glass.Cross
