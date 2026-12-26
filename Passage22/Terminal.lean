module

public import Passage22.Crown
public import Passage22.Candidate

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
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
open Stage.Doom
open Spine Spine.Passage.Chain
variable {g : Goal} {j : MachineStage g} {o x X y : ℤ} {a b t v u w h r p q z c l d s E : Time}
    {i k n m : ℕ} {e : j.New}

theorem first_terminal (ab : a ≤ b) (heat : hot j o a)
    (on : i < j.s.Q) (top : (stateRow j.r j.h o b i).age.val = j.s.U-1) :
    ∃ p, a < p ∧ p ≤ b ∧ (∀ r ∈ Set.Ico a p, ∀ k < j.s.Q,
      (stateRow j.r j.h o r k).age.val < j.s.U-1) ∧
      ∃ k < j.s.Q, switch j.h (pitch j o k) p ∧
        (stateRow j.r j.h o p k).age.val = j.s.U-1 := by
  let P (n : ℕ) := a < (n:Time) ∧ ∃ k < j.s.Q, switch j.h (pitch j o k) (n:Time) ∧
    (stateRow j.r j.h o (n:Time) k).age.val = j.s.U-1
  have hit (r : Time) (lo : a ≤ r) (k : ℕ) (site : k < j.s.Q)
      (endAt : ¬(stateRow j.r j.h o r k).age.val < j.s.U-1) : ∃ n, P n ∧ (n:Time) ≤ r := by
    let R (y : j.L.S) := (j.r.state y).age.val < j.s.U-1
    have first : R (j.h (pitch j o k) a) := by
      have width := stockWidth j
      have margin : 10000000000*j.s.Q ≤ j.s.U-(stateRow j.r j.h o a k).age.val :=
        (heat k site).trans (min_le_right _ _)
      change (stateRow j.r j.h o a k).age.val < j.s.U-1
      omega
    obtain ⟨p,ap,pr,sw,off,_⟩ := Seventeen.firstExit
      j.ground.regular.right j.ground.regular.finite lo first endAt
    obtain ⟨n,rfl⟩ := switches_integer j.gridline sw
    have bound : (stateRow j.r j.h o (n:Time) k).age.val < j.s.U := Fin.isLt _
    change ¬ (stateRow j.r j.h o (n:Time) k).age.val < j.s.U-1 at off
    exact ⟨n,⟨ap,k,site,sw,by omega⟩,pr⟩
  obtain ⟨n,ok,last⟩ := hit b ab i on top.not_lt
  have some : ∃ n, P n := ⟨n,ok⟩
  have good := Nat.find_spec some
  refine ⟨Nat.find some,good.1,(Nat.cast_le.mpr (Nat.find_min' some ok)).trans last,?_,good.2⟩
  intro r bounds k site
  by_contra bad
  obtain ⟨m,start,date⟩ := hit r bounds.1 k site bad
  exact (date.trans_lt bounds.2).not_ge (Nat.cast_le.mpr (Nat.find_min' some start))

theorem anchor_cold (body : members j.r j.h o p) (on : i < j.s.Q)
    (top : (stateRow j.r j.h o p i).age.val = j.s.U-1) :
    highRow j.r j.h o p ∧ ¬Onset.fullHeat j o p := by
  have width := stockWidth j
  have middle : j.s.Q/2 < j.s.Q := by omega
  have edge := Stage.Doom.crest (j:=j) body on
  refine ⟨?_,?_⟩
  · change 4*j.s.U ≤ 4*(stateRow j.r j.h o p (j.s.Q/2)).age.val+3*j.s.Q
    omega
  intro all
  obtain ⟨k,inside,lo,hi⟩ := Dusk.near j middle
  have site : k < j.s.Q := (Onset.bulk inside).site
  have close := pitch_distance (n:=2200) body.2.1 site _ middle lo hi
  have age : j.s.Q ≤ 8*(j.s.U-(stateRow j.r j.h o p k).age.val) :=
    (all k inside).2.trans (Nat.mul_le_mul_left _ (min_le_right _ _))
  omega

theorem Strip.first (f : Strip j o d w t)
    (warm : w+20000000000*j.s.high ≤ a) (last : b ≤ t)
    (heat : hot j o a) (loss : Phase.HoldTest.departure j o a b) :
    ∃ p, a < p ∧ p ≤ b ∧ candidate j.r j.h o p ∧
      Nineteen.anchor j.r j.h o p ∧ ¬Onset.fullHeat j o p := by
  obtain ⟨v,_,vb,held,i,on,r,ar,_,read,_,_,top,_⟩ := loss
  obtain ⟨p,ap,pr,before,k,site,sw,age⟩ :=
    first_terminal (le_self_add.trans ar.le) heat on top.1
  have pv := pr.trans_lt read.before
  have pb := pv.le.trans vb
  have pt := pb.trans last
  have wa : w ≤ a := le_self_add.trans warm
  have strip : j.Intact o a p :=
    ⟨f.subdry wa pt,Break.pitch_guard f.dry (f.warm.trans wa) pt,
      fun _ date => held _ ⟨date.1,date.2.trans_lt pv⟩⟩
  have full := Crown.crown strip ap.le (fun i good =>
    lt_of_lt_of_le (by have := stockWidth j; omega : 20000000002 < 10000000000*j.s.Q)
      (heat i good)) before
  obtain ⟨high,cold⟩ := anchor_cold full site age
  have clear := (f.reserve (warm.trans ap.le) pt).unhurt_before
    (lt_add_of_pos_right _ (Damage.positive j.s)) le_rfl
  exact ⟨p,ap,pb,⟨⟨k,site,sw⟩,clear,strip.held p ⟨ap.le,le_rfl⟩⟩,.inr ⟨full,high⟩,cold⟩

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
