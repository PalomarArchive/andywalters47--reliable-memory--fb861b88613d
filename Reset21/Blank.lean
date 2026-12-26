module

public import Reset21.Spread
public import Gacs.Paper.Frontier.DuetLatest

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Reset
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Gap15 Seventeen Seventeen.Locus
open Stage Stage.Doom WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open Damage Barrier
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {o x X y : ℤ} {s : Level}
    {a b c d h l p q r t u v w z : Time} {m n i k : ℕ} {e : j.New} {D : Bool}

theorem LongCollapse.blank (h₀ : LongCollapse j o c r v l b) (last : LastStamp j o c v) :
    ResetBlank j o r := by
  intro t date y here
  obtain ⟨k,site,rfl⟩ := Doom.aligned here
  have index : ∃ (D : Bool) (n : ℕ), n ≤ j.s.Q ∧
      (k:ℤ) = Twelve.center j.s-(n:ℤ)*sign D := by
    by_cases left : k ≤ j.s.Q/2
    · refine ⟨true,j.s.Q/2-k,by omega,?_⟩
      simp [Twelve.center,sign];omega
    refine ⟨false,k-j.s.Q/2,by omega,?_⟩
    simp [Twelve.center,sign];omega
  obtain ⟨dir,n,bound,place⟩ := index
  have size := huge j
  have pos := positive j.s
  obtain ⟨lower,upper⟩ := date
  have low : stepDay j.s b n ≤ t := by
    have fee : stepDay j.s b n ≤ b+100*j.s.high+3200300*halfRead j.s := by
      unfold stepDay
      apply add_le_add_right
      calc
        _ ≤ (j.s.Q:Time)*(3200300*j.s.high) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr bound) zero_le
        _ = _ := by unfold halfRead;ring
    have stop := h₀.date
    unfold blankStart at lower
    rify at fee size pos stop lower ⊢
    linarith only [fee,size,pos,stop,lower]
  have high : t ≤ longEnd j.s b := by
    have early := h₀.toCollapse.early last
    unfold Doom.expiry at early
    rw [two_halves] at early
    unfold blankEnd at upper
    unfold longEnd
    rify at early size pos upper ⊢
    linarith only [early,size,pos,upper]
  exact h₀.missing dir n bound site place low high here

theorem LongCollapse.returned (h₀ : LongCollapse j o c r v l b) (last : LastStamp j o c v)
    (now : Nineteen.cohort j.r j.h o v) :
    ∃ x z, blankEnd j.s r < z ∧ LastOwner (g:=g) j o x z v := by
  have early := h₀.toCollapse.early last
  unfold Doom.expiry at early
  rw [two_halves] at early
  have size := huge j
  have pos := positive j.s
  have late : blankStart j.s r ≤ v := by
    apply le_trans _ h₀.toV
    unfold blankStart longEnd
    rify at early size pos ⊢;linarith only [early,size,pos]
  have home := Ridge.Sprout.stamped now (half_in j.s)
  have clear (y : ℤ) (q : Time) (after : blankStart j.s r ≤ q)
      (before : q ≤ blankStart j.s r+600*(j.s.Q:Time)*j.s.high) :
      ¬belonging j.A o y q := by
    refine h₀.blank last q ⟨after,before.trans ?_⟩ y
    rw [mul_assoc]
    change blankStart j.s r+600*halfRead j.s ≤ blankEnd j.s r
    unfold blankStart blankEnd
    rw [add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  obtain ⟨y,n,lo,hi,gap⟩ := FirstInk.firstFrom home late (.inr clear)
  have beyond : blankEnd j.s r < n :=
    lt_of_not_ge fun stop => h₀.blank last n ⟨lo,stop⟩ y gap.1
  obtain ⟨x,z,owner⟩ := FirstInk.latest home
  exact ⟨x,z,beyond.trans_le (owner.2.2 y _ hi gap),owner⟩

end
end Gacs.Paper.Frontier.Cradle.Glass.Reset
