module

public import Passage22.Drift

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

namespace Entry
variable (f : Entry j o d w t s)
include f

theorem oldEdge (date : a+1000000000000*halfRead j.s = s)
    (lo : start j.s s ≤ v) (hi : v ≤ s+2*length j.s)
    (soon : v ≤ EarlyStrip.margin j (start j.s s))
    (now : j.liftOK o a ⟨x,v⟩ 0) :
    j.s.U ≤ (headAt j.r j.h ⟨x,v⟩).age.val + 1000000000000*j.s.Q := by
  by_contra! far
  have q := (stages j.s).1
  have cap : (headAt j.r j.h ⟨x,v⟩).age.val+2*j.s.Q ≤ Gap15.stopAt j.s := by
    unfold Gap15.stopAt Gap15.shrinkAges
    omega
  let u := s+99000*halfRead j.s
  have size := Span.wide j
  have pos := Damage.positive j.s
  have paid : paidPitch j.s (a+2*j.s.high) j.s.Q ≤ u := by
    unfold paidPitch
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
    change a+2*j.s.high+810*halfRead j.s ≤ s+99000*halfRead j.s
    rify at size pos date ⊢
    linarith only [size,pos,date]
  have time : u+((2*j.s.Q*267:ℕ):Time)*j.s.high ≤ v := by
    have eq : ((2*j.s.Q*267:ℕ):Time)*j.s.high = 534*halfRead j.s := by
      unfold halfRead
      push_cast
      ring
    rw [eq]
    unfold u
    unfold Thrust.start at lo
    rify at lo size pos ⊢
    linarith only [lo,size,pos]
  have phase : priorPhase j.s a v ((headAt j.r j.h ⟨x,v⟩).age.val+0) := by
    simpa only [Twenty.age,zero_mul,add_zero] using now.2.2
  have wa : w ≤ a := le_of_add_le_add_right (f.first.trans date.ge)
  have stop := hi.trans (le_self_add.trans f.toCoast.tail)
  have dry := f.toStrip.subdry wa stop
  obtain ⟨r,ht,y,res,mem,young,old⟩ :=
    j.inward_member (Sprout.funds j) dry now.1 le_rfl phase (j.inside_radius now.1)
      cap paid time le_rfl
  have start : s ≤ r := le_self_add.trans ht.1
  have floor : Stage.clockDate j.s a (1000000000000*j.s.Q) ≤ r := by
    unfold Stage.clockDate
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
    exact date.le.trans start
  have price := Stage.phase_floor old floor
  have live : belonging j.A o y r := ⟨sub_eq_iff_eq_add.mpr res.2.2,mem⟩
  have edge := f.edgeWindow start (ht.2.trans stop) (ht.2.trans soon) live
  change (headAt j.r j.h ⟨y,r⟩).age.val ≤ 200000000000*j.s.Q ∨
    j.s.U ≤ (headAt j.r j.h ⟨y,r⟩).age.val + 200000000000*j.s.Q at edge
  omega

theorem initial (date : a+1000000000000*halfRead j.s = s) : Initial j o a s := by
  intro x v k lo soon hi now
  have bound : j.s.U ≤ Twenty.age j.r j.h ⟨x,v⟩ k+1000000000000*j.s.Q := by
    cases k with
    | zero => simpa only [Twenty.age,zero_mul,add_zero] using f.oldEdge date lo hi soon now
    | succ k =>
      unfold Twenty.age
      rw [Nat.succ_mul]
      exact le_add_self.trans (le_add_self.trans le_self_add)
  have calls := cutCalls_cap (headAt j.r j.h ⟨x,v⟩) (show j.calls x v ≤ 133 from (march_range _).2) (by decide)
  have q := stockWidth j
  have cost : 134*j.s.U+cutCalls (headAt j.r j.h ⟨x,v⟩) (j.calls x v) ≤
      134*Twenty.age j.r j.h ⟨x,v⟩ k+67*Twenty.radius j.r j.h ⟨x,v⟩+135000000000000*j.s.Q := by
    omega
  have charge := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=Time) |>.mpr cost)
    (zero_le : (0:Time) ≤ j.s.high)
  rw [Nat.cast_add,add_mul,Nat.cast_mul,Nat.cast_ofNat,mul_assoc] at charge
  have span : v ≤ s+100000*halfRead j.s+2820*j.s.high := soon
  have size := Span.wide j
  have pos := Damage.positive j.s
  have limit : v+135000000000000*halfRead j.s ≤ pay j o s v := by
    refine le_trans ?_ le_self_add
    rify at size span pos ⊢
    linarith only [size,span,pos]
  unfold liftPrice
  dsimp only
  unfold halfRead at limit
  rify at charge limit ⊢
  linarith only [charge,limit]

end Entry

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
