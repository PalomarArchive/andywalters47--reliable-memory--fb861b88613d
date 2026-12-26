module

public import Pace22.Thaw

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Pace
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

variable {w s p : Time}

def toll (j : MachineStage g) (n : ℕ) : Time := 131*(n:Time)*j.s.high

theorem toll_mono (j : MachineStage g) (le : m ≤ n) : toll j m ≤ toll j n :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) zero_le) zero_le

theorem toll_extra (j : MachineStage g) (le : m ≤ n+1000000) :
    toll j m ≤ toll j n + block j := by
  refine (toll_mono j le).trans ?_
  unfold toll block
  push_cast
  exact le_of_eq (by ring)

theorem unitBlock (j : MachineStage g) : 1 ≤ block j :=
  (Shoulder.unit j).trans
    (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 131000000))

structure Reading (j : MachineStage g) (o x : ℤ) (b t s : Time) : Prop where
  start : b ≤ s
  finish : s ≤ t
  mem : belonging j.A o x s
  hot : threshold j.s ≤ Phase.phase j x s

theorem Reading.bounds (r : Reading j o x b t s) :
    threshold j.s ≤ posAge j x s ∧ threshold j.s ≤ j.s.U-posAge j x s :=
  le_min_iff.mp r.hot

/-- All charges refer to the same physical pitch. The early bound
provides one complete block before every hot observation. -/
structure Account (j : MachineStage g) (o x : ℤ) (b t : Time) : Prop where
  endAge : posAge j x t ≤ 2*j.s.Q
  pay : ∀ s, Reading j o x b t s → b+block j ≤ s ∧ LocalRate j o x s t

namespace Account
variable (bill : Account j o x b t)
include bill

theorem past (seen : Reading j o x b t s) :
    b+toll j (posAge j x s) ≤ s+toll j (threshold j.s) := by
  obtain ⟨n,hn⟩ := exists_nat_ge s
  have price : s ≤ b+(n:Time)*block j :=
    hn.trans ((le_mul_of_one_le_right zero_le (unitBlock j)).trans le_add_self)
  clear hn
  induction n generalizing s with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at price
    have h := (bill.pay s seen).1
    have p := unitBlock j
    rify at h p price; linarith only [h,p,price]
  | succ n ih =>
    obtain ⟨start,rate⟩ := bill.pay s seen
    obtain ⟨r,date⟩ := exists_add_of_le (le_add_self.trans start)
    rw [add_comm] at date
    have br := le_of_add_le_add_right (start.trans date.le)
    have rs : r ≤ s := le_self_add.trans date.ge
    obtain ⟨mem,_,order,step⟩ := rate r s rs seen.finish date.le le_self_add date.le
    have paid : b+toll j (posAge j x r) ≤ r+toll j (threshold j.s) := by
      by_cases hot : threshold j.s ≤ Phase.phase j x r
      · rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at price
        exact ih ⟨br,rs.trans seen.finish,mem,hot⟩ (le_of_add_le_add_right (date.ge.trans price))
      have low : posAge j x r ≤ threshold j.s := by
        have bound := seen.bounds.2
        change ¬ threshold j.s ≤ min (posAge j x r) (j.s.U-posAge j x r) at hot
        omega
      exact add_le_add br (toll_mono j low)
    have up := toll_extra j step
    apply le_trans (add_le_add_right up b)
    rw [←add_assoc,date,add_right_comm r]
    exact add_le_add_left paid _

theorem future (seen : Reading j o x b t s) :
    s+toll j (j.s.U-posAge j x s) ≤ t+toll j (threshold j.s) := by
  obtain ⟨n,hn⟩ := exists_nat_ge t
  have price : t ≤ s+(n:Time)*block j :=
    hn.trans ((le_mul_of_one_le_right zero_le (unitBlock j)).trans le_add_self)
  clear hn
  induction n generalizing s with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at price
    have eq := le_antisymm seen.finish price
    have bound := seen.bounds.1
    rw [eq] at bound
    have endAge := bill.endAge
    have tight := scale_room j
    omega
  | succ n ih =>
    let r := min t (s+block j)
    have sr : s ≤ r := le_min seen.finish le_self_add
    have rt : r ≤ t := min_le_left _ _
    have short : r ≤ s+block j := min_le_right _ _
    obtain ⟨_,mem,order,step⟩ := (bill.pay s seen).2 s r sr rt le_self_add short short
    have date : r = s+block j := by
      rcases min_choice t (s+block j) with l|r'
      · change r = t at l
        rw [l] at order
        have bound := seen.bounds.1
        have endAge := bill.endAge
        have tight := scale_room j
        omega
      exact r'
    have paid : r+toll j (j.s.U-posAge j x r) ≤ t+toll j (threshold j.s) := by
      by_cases hot : threshold j.s ≤ Phase.phase j x r
      · rw [Nat.cast_succ,add_mul,one_mul,←add_assoc,add_right_comm,←date] at price
        exact ih ⟨seen.start.trans sr,rt,mem,hot⟩ price
      have low : j.s.U-posAge j x r ≤ threshold j.s := by
        have bound := seen.bounds.1
        change ¬ threshold j.s ≤ min (posAge j x r) (j.s.U-posAge j x r) at hot
        omega
      exact add_le_add rt (toll_mono j low)
    have up := toll_extra j (m:=j.s.U-posAge j x s) (n:=j.s.U-posAge j x r) (by omega)
    apply le_trans (add_le_add_right up s)
    rw [←add_assoc,add_right_comm,←date]
    exact paid

theorem exclude (short : t ≤ b+130*Blank.cycleCost j)
    (margin : 262*threshold j.s < j.s.U) (seen : Reading j o x b t s) : False := by
  have left := bill.past seen
  have right := bill.future seen
  have pos := Damage.positive j.s
  have high : posAge j x s ≤ j.s.U := by
    have low := seen.bounds.2
    have tight := scale_room j
    omega
  have split : toll j (posAge j x s) + toll j (j.s.U-posAge j x s) = 131*Blank.cycleCost j := by
    unfold toll Blank.cycleCost
    rw [←add_mul,←mul_add,←Nat.cast_add,Nat.add_sub_of_le high]
    ring
  have debt : 2*toll j (threshold j.s) < Blank.cycleCost j := by
    have p := mul_lt_mul_of_pos_right (Nat.cast_lt.mpr margin) pos
    unfold toll Blank.cycleCost
    rw [Nat.cast_mul,Nat.cast_ofNat] at p
    exact lt_of_eq_of_lt (by ring) p
  rify at left right short split debt
  linarith only [left,right,short,split,debt]

end Account
end
end Gacs.Paper.Frontier.Cradle.Glass.Pace
