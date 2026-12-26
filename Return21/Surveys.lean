module

public import Return21.Execution
public import Gacs.Paper.Frontier.DuetNoRelapse
public import Gacs.Paper.Frontier.DuetImpactShoulders

/-! A later old home nonmember would force a new empty interval.
Each inspected date pays for its own column and adjacent reads. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k : ℕ} {dye : Bool}


open Ridge Ridge.Barrier

theorem FreshSource.noRelapse (src : FreshSource j o p x b t) {y : ℤ}
    (terminal : belonging j.A o y t) (z : ℤ) (v : Time)
    (early : b+1200*(j.s.Q:Time)*j.s.high ≤ v) (done : v ≤ t)
    (base : Twelve.colony z (atCell j.A ⟨z,v⟩).toHead = o)
    (old : Mature (atCell j.A ⟨z,v⟩) (15000000*j.s.Q)) : False := by
  have last := src.owner
  have pv : p ≤ v := (le_self_add.trans src.paid).trans (le_self_add.trans early)
  let M := (j.s.Q:Time)*j.s.high
  have high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have qsize := (stages j.s).1
  have wide : 3*j.s.high ≤ M :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show 3 ≤ j.s.Q by omega)) zero_le
  rw [mul_assoc] at early
  change b+1200*M ≤ v at early
  obtain ⟨a,aa⟩ := exists_add_of_le (show 1190*M ≤ v by
    rify at early high wide ⊢;linarith only [early,high,wide,NNReal.coe_nonneg b])
  let w := a+2*j.s.high
  let u := w+600*M
  have floor : 2*j.s.high ≤ a := by
    rify at early high wide aa ⊢;linarith only [early,high,wide,aa,NNReal.coe_nonneg b]
  have span : v ≤ a+reachSpan j.s := by
    unfold reachSpan
    rw [mul_assoc]
    change v ≤ a+10000000*M
    rify at aa high wide ⊢;linarith only [aa,high,wide]
  have bw : b < w := by
    unfold w
    rify at aa early wide high ⊢;linarith only [aa,early,wide,high]
  have sw : a+j.s.high < w := by
    unfold w
    rify at high ⊢;linarith only [high]
  have pay : u+oldLag j.s j.s.Q ≤ v := by
    have eq : oldLag j.s j.s.Q = 533*M := by unfold oldLag M;ring
    rw [eq]
    unfold u w
    rify at wide high aa ⊢;linarith only [wide,high,aa]
  have endAt : w ≤ t := le_self_add.trans ((le_self_add.trans pay).trans done)
  have scan : Survey j o a v := fun i site => ⟨src.clear _ done (pv.trans le_self_add) i site,floor,span⟩
  have sheet := oldSurvey j (Ridge.Sprout.funds j) scan base old le_rfl (sw.trans_le le_self_add) pay
  have gap (X : ℤ) (q : Time) (lo : w ≤ q) (hi : q ≤ w+600*(j.s.Q:Time)*j.s.high)
      (active : belonging j.A o X q) : False := by
    obtain ⟨i,on,rfl⟩ := Cradle.Splice.spot active
    rw [mul_assoc] at hi
    exact ((sheet i on).1 _ (sw.trans_le lo) hi).1.former active.2
  obtain ⟨Y,n,st,finish,act⟩ := firstFrom terminal endAt (.inr gap)
  exact (bw.trans_le st).not_ge (last.2.2 Y n finish act)

theorem ReturnWindow.column (win : ReturnWindow j o p t) (mid : Stage.inside j.s i 1)
    (start : p ≤ v) (floor : 2*j.s.high ≤ v) :
    Seventeen.Locus.Column j.A (pitch j o i) v t ∧
      ∀ u ∈ Set.Icc v t, viewed j.A (pitch j o i) u := by
  have clearAt (k : ℕ) (one : i-k+(k-i) ≤ 1) (y : Time) (range : y ∈ Set.Icc v t) :
      viewed j.A (pitch j o k) y := by
    apply win.view range.2 ((start.trans range.1).trans le_self_add) (floor.trans range.1)
    unfold Stage.inside at mid
    omega
  have left : 0 < i := lt_trans Nat.zero_lt_one mid.1
  refine ⟨⟨j.ground,rfl,rfl,rfl,?_,?_,?_⟩,clearAt i (by omega)⟩
  · exact (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 2)).trans floor
  · intro y range _
    exact clearAt i (by omega) y ⟨range.1.le,range.2⟩ y le_rfl
      (lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered))
  · intro side y range
    cases side
    · cases i with
      | zero => omega
      | succ l =>
        rw [(j.pitch_next o l).2]
        exact clearAt _ (by omega) y range
    rw [(j.pitch_next o i).1]
    exact clearAt _ (by omega) y range

theorem returnOffset (j : MachineStage g)
    (f : Scalar.Symbols j.s) (away : Twenty.outside (fun _ => 0) f.val)
    (k : Scalar.Bits j.s (Ribbon.receiver305 g).degree) :
    Stage.inside j.s (Caller.offset j.s f k) Curtain.radius := by
  let W := 54*j.s.P
  let A := Ribbon.receiver305 g
  have sz : 2*1000000000000000 + 60 ≤ W := Curtain.wideFee A.scale (Assembly.receiver.room g)
  have usd : 11*((Height.checks j.s + 8)*W) ≤ 2*j.s.Q :=
    Recover.packed j.s A.scale A.width
  have bit : k.val < W := k.isLt.trans_eq (Height.width j.s A.scale)
  have far : 2 ≤ f.val := by
    have left : ¬(0 ≤ f.val ∧ f.val < 0+2) := away 0
    omega
  have low := Nat.mul_le_mul_left W far
  have high := Nat.mul_le_mul_right W (show f.val+1 ≤ Height.checks j.s+8 from f.isLt)
  rw [Nat.mul_two] at low
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm f.val] at high
  have small : Curtain.radius ≤ 1000000000000000 := by decide
  change Stage.inside j.s (W*f.val+k.val) Curtain.radius
  unfold Stage.inside
  omega

end
end Gacs.Paper.Frontier.Cradle.Glass

