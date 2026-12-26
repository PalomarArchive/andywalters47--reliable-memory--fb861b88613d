module

public import Phase22.Mark

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Phase
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier Damage

variable {g : Goal} {j : MachineStage g} {o x y X : ℤ} {a b t v u h r l z c : Time}
    {i m n k q D : ℕ} {e : j.New}

def deadline (s : Level) (a : Time) (n : ℕ) := beginRim s a+(familyPrice n:Time)*s.high

theorem pays (s : Level) (a : Time) (n : ℕ) :
    deadline s a n + markTime s (n+1) + killTime s n ≤ deadline s a (n+1) := by
  unfold deadline
  rw [add_assoc,add_assoc,← add_assoc ((familyPrice n:Time)*s.high)]
  apply add_le_add_right
  rify
  exact nextPrice s n

theorem within (j : MachineStage g) (a : Time) (cap : n ≤ 44) :
    deadline j.s a n ≤ a+4000000000*j.s.high := by
  have bound : familyPrice n ≤ 3175920000 := by
    have h : familyPrice n ≤ familyPrice 44 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul cap (Nat.succ_le_succ cap))
    exact h.trans (by decide)
  unfold deadline beginRim
  have cost : (familyPrice n:Time)*j.s.high ≤ 3175920000*j.s.high :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast bound) zero_le
  have pos := Damage.positive j.s
  rify at cost pos ⊢
  linarith only [pos,cost]

variable (w : RimTests j.A o y true a b) (date : b = a+9000000000*j.s.high)
    (prior : ∀ v, a ≤ v → v+5000000000*j.s.high ≤ b →
      belonging j.A o y v → phase j y v ≤ D)
include w date prior

/-- Advance the clock even if the next root is cold. The induction
    records only the absence of the previously charged hot classes. -/
theorem clear (cap : n ≤ 44) : Gone j o y a b (deadline j.s a n) D n := by
  have span : b ≤ a+10000000000*j.s.high :=
    date.le.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  induction n with
  | zero =>
    intro k lt
    omega
  | succ n ih =>
    have old := ih (by omega)
    have paid := pays j.s a n
    intro k bound hot i t late done heir
    rcases (Nat.le_of_lt_succ bound).lt_or_eq with less|eq
    · exact old k less hot i t (le_self_add.trans (le_self_add.trans (paid.trans late))) done heir
    subst k
    let v := deadline j.s a n + markTime j.s (n+1)
    have warm : beginRim j.s a ≤ deadline j.s a n := le_self_add
    have early : a ≤ v := le_self_add.trans (warm.trans le_self_add)
    have vt : v+killTime j.s i ≤ t :=
      (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr heir.distance.1)
        (show 0 ≤ 6000*j.s.high from zero_le)) _).trans (paid.trans late)
    refine recedes w span old hot (by omega) warm le_rfl ?_ vt done heir
    intro h
    have endAt : v ≤ b := le_self_add.trans (vt.trans done)
    have clock : v+5000000000*j.s.high ≤ b := by
      have stop : v ≤ a+4000000000*j.s.high := le_self_add.trans (paid.trans (within j a cap))
      rw [date]
      apply (add_le_add_left stop _).trans
      rw [add_assoc,←add_mul]
      norm_num
    have here : belonging j.A o y v := by simpa [Locus.ray] using h.current.2
    have low := prior v early clock here
    have high : D+n*3000000000000 < phase j y v := by
      simpa [depth,Locus.ray] using lower w span hot (by omega) h endAt
    omega

theorem epoch (here : belonging j.A o y b) : phase j y b ≤ D+200000000000000 := by
  by_contra! very
  have pos := Damage.positive j.s
  have warm : startRim j.s a < b := by
    unfold startRim
    rw [date]
    exact add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num) pos) _
  have atZero : belonging j.A o ((ray j.s y true).place 0) b := by simpa [Locus.ray] using here
  obtain ⟨q,current⟩ := w.classify (j.protocol (Sprout.funds j)) j.clearClock j.orders
    (by decide : 0 ≤ 75) warm le_rfl atZero
  have cap := current.limited
  rw [show healSpan = 43 by decide] at cap
  have hot : Hot j o y a b D q := by
    refine ⟨0,b,le_rfl,current,?_⟩
    simp only [depth,Locus.ray,Nat.cast_zero,zero_mul,add_zero]
    omega
  have time : deadline j.s a 44 ≤ b := (within j a le_rfl).trans
    ((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans date.ge)
  exact clear w date prior (n:=44) le_rfl q (by omega) hot 0 b time le_rfl current

end
end Gacs.Paper.Frontier.Cradle.Glass.Phase
