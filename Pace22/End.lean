module

public import Pace22.Tariff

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

theorem capacity (j : MachineStage g) : 10000000000000000*j.s.Q ≤ Wake.scale j.s := by
  have high : 10000000000000000 ≤ j.s.plan.R :=
    (by decide : 10000000000000000 ≤ Lift21.wideEnough).trans (Ribbon.receiver305 g).margins.smallGap
  have p : 0 < j.s.next.P := (Eleven.lengths j.s.plan (j.s.n+1)).2.2.1
  exact Nat.mul_le_mul_right _ (high.trans (Nat.le_mul_of_pos_right _ p))

theorem margin (j : MachineStage g) : 262*threshold j.s < j.s.U := by
  have large := capacity j
  have compute := Wake.computeScale j.s
  have room := Glass.half j.s
  have width := stockWidth j
  unfold threshold
  omega

theorem finalAge (e : j.New) (_init : j.startBirth) (site : i < j.s.Q) :
    posAge j (pitch j e.x i) e.v ≤ 2*j.s.Q := by
  have current := e.cap
  obtain ⟨row,low⟩ := current.2.1 e.v le_rfl le_self_add
  have mid : j.s.Q/2 < j.s.Q := by omega
  have near := pitch_distance (n:=j.s.Q/2) row.2.1 mid i site (by omega) (by omega)
  change (stateRow j.r j.h e.x e.v i).age.val ≤ _
  change 4*(stateRow j.r j.h e.x e.v (j.s.Q/2)).age.val ≤ 3*j.s.Q at low
  omega

theorem coldStart (route : Shoulder.Route j e c X z x b)
    (ed : Edition (g:=g) j e.x i (a+2*j.s.high) w e.v)
    (stamp : a+584*halfRead j.s = b) (near : b ≤ z+2000000*j.s.high)
    (site : i < j.s.Q) (inside : Stage.inside j.s i 1000000000000000)
    (safe : j.cleanStrip e.x i 1000000000000000 c e.v)
    (seen : Reading j e.x (pitch j e.x i) b e.v s) :
    b+5000*halfRead j.s < s := by
  by_contra! close
  have time : s-b ≤ 5000*halfRead j.s := tsub_le_iff_right.mpr (close.trans (add_comm _ _).le)
  have size := Blank.room j
  have pos := Damage.positive j.s
  have large := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (capacity j)) (show 0 ≤ j.s.high from zero_le)
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc] at large
  change 10000000000000000*halfRead j.s ≤ _ at large
  have early : 12000*halfRead j.s + 200000*(s-b) < (Wake.scale j.s:Time)*j.s.high := by
    rify at time size pos large ⊢; linarith only [time,size,pos,large]
  have price := Wake.phaseIfEarly route ed stamp near site inside safe
    seen.start seen.finish seen.mem early
  have hot := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr seen.hot) (show 0 ≤ j.s.high from zero_le)
  unfold threshold at hot
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc] at hot
  change 10000000000*halfRead j.s ≤ _ at hot
  unfold Phase.Budget at price
  rify at time size pos hot price
  linarith only [time,size,pos,hot,price]

theorem account (route : Shoulder.Route j e c X z x b)
    (ed : Edition (g:=g) j e.x i (a+2*j.s.high) w e.v)
    (stamp : a+584*halfRead j.s = b) (near : b ≤ z+2000000*j.s.high)
    (site : i < j.s.Q) (inside : Stage.inside j.s i 1000000000000000)
    (safe : j.cleanStrip e.x i 1000000000000000 c e.v) :
    Account j e.x (pitch j e.x i) b e.v := by
  refine ⟨finalAge e route.init site,?_⟩
  intro s seen
  have late := coldStart route ed stamp near site inside safe seen
  have size := Blank.room j
  have pos := Damage.positive j.s
  refine ⟨?_,localRate ed ?_ seen.finish seen.mem seen.hot⟩
  · unfold block
    rify at size pos late ⊢;linarith only [size,pos,late]
  unfold Phase.TouchStrip.floorAt
  rw [mul_assoc (3000:Time)]
  change a+2*j.s.high+3000*halfRead j.s+10*j.s.high+20000000000*j.s.high ≤ s
  rify at size pos stamp late ⊢; linarith only [size,pos,stamp,late]

theorem guarded (route : Shoulder.Route j e c X z x b)
    (near : b ≤ z+2000000*j.s.high)
    (short : e.v ≤ b+130*Blank.cycleCost j) : Wake.Guard j e c b := by
  intro a w f k i y d stamp _ site inside safe ed q r start stop _ step mem lo hi _
  have bill := account route ed stamp near site inside safe
  have hot : Wake.scale j.s ≤ 4*Phase.phase j y q :=
    Wake.hot (Stage.Pending.room_of_width j.s (Assembly.receiver.room g)) lo hi
  refine bill.exclude short (margin j) (s:=q) ⟨start,step.before.le.trans stop,mem,?_⟩
  change threshold j.s ≤ Phase.phase j y q
  have size := capacity j
  unfold threshold
  omega

end
end Gacs.Paper.Frontier.Cradle.Glass.Pace
