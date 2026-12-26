module

public import Phase22.Advance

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

variable {w : Time}

/-- The iteration needs its early estimate only on the fixed protected site. -/
def Early (j : MachineStage g) (o y : ℤ) (z b t : Time) :=
  ∀ v, b ≤ v → v ≤ t → v ≤ z+100000000000000*j.s.high →
    belonging j.A o y v → Budget j y b v

theorem pointwiseUntil (e : j.New) (i : ℕ) (init : j.startBirth)
    (ed : Edition (g:=g) j e.x i (a+2*j.s.high) w e.v)
    (stamp : a+584*halfRead j.s = b)
    (near : b ≤ z+2000000*j.s.high) {cutoff : Time} (stop : cutoff ≤ e.v)
    (base : Early j e.x (pitch j e.x i) z b cutoff)
    (lo : b ≤ t) (hi : t ≤ cutoff) (mem : belonging j.A e.x (pitch j e.x i) t) :
    (phase j (pitch j e.x i) t:Time)*j.s.high ≤ 3000*halfRead j.s+50000*(t-b) := by
  have size := Blank.room j
  have pos := Damage.positive j.s
  let step := 5000000000*j.s.high
  let start := z+100000000000000*j.s.high
  obtain ⟨n,hn⟩ := exists_nat_ge t
  have paid : t ≤ start + (n:Time)*step :=
    hn.trans ((le_mul_of_one_le_right zero_le ((Shoulder.unit j).trans
      (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 5000000000)))).trans le_add_self)
  clear hn
  change Budget j (pitch j e.x i) b t
  induction n generalizing t with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at paid
    exact base t lo hi paid mem
  | succ n prev =>
    rcases le_or_gt t start with early|later
    · exact base t lo hi early mem
    have first : b+9000000000*j.s.high ≤ t := by
      unfold start at later
      rify at pos near later ⊢
      linarith only [pos,near,later]
    obtain ⟨u,date⟩ := exists_add_of_le (le_add_self.trans first)
    rw [add_comm] at date
    have past := le_of_add_le_add_right (first.trans date.le)
    have ready : a+100006*j.s.high ≤ u := by
      rify at past stamp pos size ⊢
      linarith only [past,stamp,pos,size]
    refine advance e i init ed past ready date (hi.trans stop) mem ?_
    intro v low time here
    have h : v ≤ t := le_self_add.trans time
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc] at paid
    exact prev (past.trans low) (h.trans hi) here
      (le_of_add_le_add_right (time.trans paid))

theorem pointwiseFrom (e : j.New) (i : ℕ) (init : j.startBirth)
    (ed : Edition (g:=g) j e.x i (a+2*j.s.high) w e.v)
    (stamp : a+584*halfRead j.s = b)
    (near : b ≤ z+2000000*j.s.high) (_short : e.v ≤ b+1300*halfRead j.s)
    (base : Early j e.x (pitch j e.x i) z b e.v)
    (lo : b ≤ t) (hi : t ≤ e.v) (mem : belonging j.A e.x (pitch j e.x i) t) :
    (phase j (pitch j e.x i) t:Time)*j.s.high ≤ 3000*halfRead j.s+50000*(t-b) := by
  exact pointwiseUntil e i init ed stamp near le_rfl base lo hi mem

theorem restriction {t : Time} (bound : Budget j y b t) (duration : t ≤ b+1300*halfRead j.s) :
    phase j y t ≤ 100000000*j.s.Q := by
  have price : t-b ≤ 1300*halfRead j.s := tsub_le_iff_right.mpr (duration.trans (add_comm _ _).le)
  have pos := Damage.positive j.s
  suffices (phase j y t:Time)*j.s.high ≤ ((100000000*j.s.Q:ℕ):Time)*j.s.high by
    exact_mod_cast le_of_mul_le_mul_right this pos
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
  change _ ≤ 100000000*halfRead j.s
  apply bound.trans
  have size := Blank.room j
  rify at pos size price ⊢
  linarith only [pos,size,price]

end
end Gacs.Paper.Frontier.Cradle.Glass.Phase
