module

public import Delay22.Pin

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Delay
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

open Shoulder (Pick)
open Spine.Passage.Chain
open Blank
theorem slow (r : FirstHigh j o c l h) : c+130*cycleCost j ≤ h := by
  let p := j.s.Q/2
  let y := Nineteen.place j.s o p
  let z := l+2820*j.s.high
  have size := Debit.broadWidth j
  have on : p < j.s.Q := by unfold p; omega
  have pos : 0 < j.s.high := Damage.positive j.s
  have long : z < h := by
    refine lt_of_lt_of_le (add_lt_add_right ?_ l) r.paid
    apply mul_lt_mul_of_pos_right _ pos
    unfold Stage.lead
    exact_mod_cast (show 2820 < 2822+1344*j.s.Q by omega)
  have start : l ≤ z := le_self_add
  have st := r.strip.strip
  have run (a b : Time) (lo : l ≤ a) (hi : b ≤ h) (ab : a ≤ b) :
      MemberRun j.A y a b := by
    refine ⟨j.ground,ab,?_,?_⟩
    · exact fun u hu => ((st.rows _ ⟨lo.trans hu.1,hu.2.trans hi⟩).2.2 p on).2
    · exact fun u hu => st.safe _ on u ⟨lo.trans hu.1,hu.2.trans hi⟩
  have price : ageAt j y z ≤ j.s.plan.K*j.s.Q+j.s.Q+5642 := by
    have before (u : Time) (d : u ∈ Set.Icc l z) :
        (j.A.F (j.h y u)).age.val < j.s.U-1 := by
      have small := r.before u ⟨d.1,d.2.trans_lt long⟩
      change (j.A.F (j.h y u)).age.val+j.s.Q < j.s.U at small
      omega
    have bound := j.body_drift (n:=2820) (run l z le_rfl long.le start) (by norm_num [z]) before
    have open₀ : 2*(j.A.F (j.h y l)).age.val ≤ j.s.plan.K*j.s.Q+2*j.s.Q := r.strip.start.2
    change (j.A.F (j.h y z)).age.val ≤ _
    omega
  have free (u : Time) (tu : z ≤ u) (uh : u ≤ h) : (j.A.F (j.A.h y u)).frozen.val = 0 :=
    j.thawed_rim st.dry st.safe (fun _ d => (st.rows _ d).cohort)
      (lt_of_lt_of_le (add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num : (2817:Time)<2820) pos) l) tu)
      uh (j.rim_self on) (j.row_resident (st.rows _ ⟨start.trans tu,uh⟩) on)
  have bound (k : ℕ) (u : Time) (zu : z ≤ u) (uh : u ≤ h)
      (limit : u ≤ z+(k:Time)*(131000000*j.s.high)) :
      ageAt j y u ≤ j.s.plan.K*j.s.Q+j.s.Q+5642+k*1000000 := by
    induction k generalizing u with
    | zero =>
      simp only [Nat.cast_zero,zero_mul,add_zero] at limit ⊢
      exact zu.antisymm limit ▸ price
    | succ k ih =>
      let a := z+(k:Time)*(131000000*j.s.high)
      rcases le_or_gt u a with fast|later
      · have b := ih _ zu uh fast
        exact b.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _)
      have za : z ≤ a := le_self_add
      have b := ih _ za (later.le.trans uh) le_rfl
      have lag : u ≤ a+131000000*j.s.high := by
        rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at limit
        exact limit
      have small := MailTime.Coil.paceRate (run a u (start.trans za) uh later.le)
        (fun _ d => free _ (za.trans d.1) (d.2.trans uh)) lag
      rw [Nat.succ_mul, ← Nat.add_assoc]
      exact small.trans (Nat.add_le_add_right b _)
  let n := j.s.U / 1000000 - 10*j.s.Q - j.s.plan.K*j.s.Q
  have cap : 10000000000000000*j.s.Q ≤ j.s.U := by
    refine (Pace.capacity j).trans ?_
    unfold Wake.scale Level.U Level.stop Level.growing Level.process
    omega
  have kq : 400000000*(j.s.plan.K*j.s.Q) ≤ j.s.U := by
    have a := Nat.mul_le_mul_right (j.s.plan.K*j.s.Q) r.strip.room
    have b : j.s.plan.R*(j.s.plan.K*j.s.Q) ≤ j.s.plan.K*j.s.plan.R*j.s.next.P*j.s.Q := by
      have p : 0 < j.s.next.P := (Eleven.lengths j.s.plan (j.s.n+1)).2.2.1
      calc j.s.plan.R*(j.s.plan.K*j.s.Q) = j.s.plan.K*j.s.plan.R*1*j.s.Q := by ring
        _ ≤ j.s.plan.K*j.s.plan.R*j.s.next.P*j.s.Q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ p)
    have c := (Ballot.margin j.s r.strip.room).2
    have d : j.s.plan.K*j.s.plan.R*j.s.next.P*j.s.Q ≤ j.s.process := le_add_self
    omega
  have bill : 130*j.s.U+2 ≤ n*131000000 := by unfold n; omega
  have pay := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr bill) (zero_le : (0:Time) ≤ j.s.high)
  push_cast at pay
  have endAt : c+130*cycleCost j ≤ z+(n:Time)*(131000000*j.s.high) := by
    rw [←r.start,cycleCost]
    unfold z
    rify at pos pay ⊢
    linarith only [pay,pos]
  by_contra! early
  have cost := bound n h long.le le_rfl (early.le.trans endAt)
  have danger : ¬ageAt j y h+j.s.Q < j.s.U := r.high
  unfold n at cost
  omega

end
end Gacs.Paper.Frontier.Cradle.Glass.Delay
