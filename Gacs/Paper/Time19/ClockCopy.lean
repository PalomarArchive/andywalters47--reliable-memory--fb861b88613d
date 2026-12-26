module

public import Gacs.Paper.Time19.ShortStop
public import Gacs.Paper.Time19.LocalShield
public import Gacs.Paper.Frontier.ShelterHome

@[expose] public section

namespace Gacs.Paper.Frontier.Time19
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.Pending WorkBand
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
noncomputable section

variable {D : Design} {δ : ℝ} {j : Stage D δ} {o : ℤ}
  {lo hi t v w q r z a u : Time} {pivot : ℕ}

open Stage.WindowCost Stage.WindowCost.LiveWindow FinishSpan
open WorkBand.Cycle WorkBand.Loading
open Gacs.Paper.Uniform Live Ribbon Live.Parity.Height

set_option maxHeartbeats 3200000 in
theorem clockCopy (bank : Shelter.ProtectedHome) : ClockCopy := by
  intro clock g j e h init live hit p
  let a := Ribbon.receiver305 g
  have b := openEnough g j e h p
  have room := Assembly.receiver.room g
  have lower := p.elapsed
  have date : e.u ≤ h := le_self_add.trans lower
  have dry := p.dry
  have safe := p.safe
  have last := p.stop
  have paid := p.paid
  have good := machineClean a j (o:=e.x) (lo:=afterStorm e) (hi:=h)
  let arg := atMachine a j e.x (afterStorm e) h
  have data := actualFeeds a j b
  have final := liveTerminal g e init live
  have alive : (j.U.Tr arg).1.kind ≠ .vac := by
    intro gone
    have bye : Doom.agreed j e.x h :=
      fun _ on => (Cycle.gate g e b data good on).trans (decide_eq_true (.inr gone))
    have pos : 0 < (Nineteen.lookback j.s:Time) := by
      have := (stages j.s).1
      have := (scales_pos j.s.plan.large j.s.n).2.2
      unfold Nineteen.lookback
      positivity
    exact expiry j e b room init date last paid dry bye
      ⟨_,le_rfl,lt_add_of_pos_right _ pos,final⟩
  have stop := stopEarly clock g j e h init hit p
  have home := Shelter.protectedFull bank g j e (e.recover (hitsIsland g e hit)) init
    _ _ _ (beginAfter e) last (fun _ bad _ => stormBound g e hit bad) b
  have old : arg.center.2.1.kind ≠ .vac := by
    have kinds := congrArg (fun z : j.U.S => z.2.1.kind) home
    intro gone
    have bare : (bareMachine a j e.x (afterStorm e) h).center.2.1.kind = .vac := gone
    exact taskOld g e init ((content_kind a j).trans (kinds.symm.trans bare))
  have code := ending g e b data good init old alive ⟨paid,last,.inr stop,dry,safe,final⟩
  let z : j.U.S := carried (lo:=afterStorm e) (hi:=h) g e arg
  have enc := code.2
  refine ⟨scalarInput j.s a.degree z,?_⟩
  change Nineteen.close (utilPacket a.frame j.n a.scale) _
    (putRand (a.headerWidth j.n) z.1 (scalarInput j.s a.degree z))
  erw [restore (a.headerWidth j.n) z,Nineteen.close,show _ = _ from enc]
  exact ⟨fun _ => 0,fun _ hit => (hit rfl).elim⟩
end
end Gacs.Paper.Frontier.Time19
