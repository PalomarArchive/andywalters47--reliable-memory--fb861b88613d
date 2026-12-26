module

public import Provenance22.Occupied
public import Provenance22.Backwatch

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Provenance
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

theorem ordered (prior : Blackout j e) (last : LastStamp j e.x c e.v)
    (owner : LastOwner (g:=g) j e.x x b e.v) : b ≤ c := by
  obtain ⟨u,stamp,all⟩ := prior
  have uc : u ≤ c := le_of_not_gt (fun cu => last.final u cu stamp.strict stamp.stamp)
  exact (all x b owner).trans uc

/-- The alternative to the early strike in ResetOrigin puts a
last owner strictly after the last stamp. -/
theorem gap (prior : Blackout j e) (last : LastStamp j e.x c e.v)
    (reset : ResetOrigin j e) (cr : c ≤ r) (loss : GapDates j e.x r e.v) :
    ∃ u, FirstGap j e.x c u e.v ∧ EarlyStrike j e.x c u := by
  obtain ⟨u,first⟩ := Glass.Barrier.first_gap last cr loss
  rcases reset.2 c u last first with paid|⟨_,_,y,w,after,owner⟩
  · exact ⟨u,first,paid⟩
  exact (after.not_ge ((ordered prior last owner).trans (first.after.trans le_self_add))).elim

theorem damage (last : LastStamp j e.x c e.v)
    (hit : Damage.Hit j e.x c e.v X z)
    (cluster : Damage.Cluster j e.x d e.v X z)
    (missing : ¬j.clearBand e.x d c) :
    ∃ y q, j.reach e.x y ∧ c < q+23*j.s.high ∧ q ≤ c+3*j.s.high ∧
      j.h y q ∈ j.L.L.bad ∧ (q ≤ c → y ∉ Ten.I j.s.next.B e.x false) := by
  unfold Stage.clearBand at missing
  push Not at missing
  obtain ⟨y,on,q,lo,hi,bad⟩ := missing
  have other : Damage.Hit j e.x d e.v y q :=
    ⟨on,lo.trans_le (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _),
      hi.trans (add_le_add_left last.strict.le _),bad⟩
  have same := (cluster.close other).2.2
  have early := hit.2.1
  have near : c < q+23*j.s.high := by
    rify at same early ⊢;linarith only [same,early]
  refine ⟨y,q,on,near,hi,bad,?_⟩
  intro before loc
  have fee : 23*j.s.high ≤ Fifteen.splitT Fifteen.paidIsland j.s.high := by
    have p : Fifteen.splitN Fifteen.paidIsland = 19668 := by decide
    have b : Twelve.p₂ = 2838 := rfl
    rw [Fifteen.splitT,tau,p,b,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
  exact last.stamp.1.2.1 y loc q (before.trans le_self_add) (near.trans_le (add_le_add_right fee _)) bad

theorem classified (init : j.startBirth) (window : LossWindow j e) (reset : ResetOrigin j e)
    (native : ¬DryVacant j e) (no : ¬Passage j e) (prior : Blackout j e) :
    Provenance j e := by
  intro c last
  have row := e.cap.1.2.2
  obtain ⟨x,b,owner⟩ := FirstInk.latest (Sprout.stamped row (show 0 < j.s.Q by
    have := stockWidth j;omega))
  have bc := ordered prior last owner
  have existsHit : ∃ X z, Damage.Hit j e.x c e.v X z := by
    by_contra absent
    exact native ⟨c,last,fun X z hit => absent ⟨X,z,hit⟩⟩
  obtain ⟨X,z,hit⟩ := existsHit
  have bz : b ≤ z+2000000*j.s.high :=
    (bc.trans hit.2.1.le).trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  have time := Blackout.hitTiming init no last.recent owner bz hit
  have late : e.v+halfRead j.s < z+j.s.next.high :=
    (add_le_add_right (le_mul_of_one_le_left zero_le (by norm_num)) _).trans_lt time
  obtain ⟨young,cluster⟩ := Backwatch.prior_watch last hit late
  have present : j.clearBand e.x (c-j.s.next.high+200*j.s.high) c →
      j.U.L.present (RawPrint j e.x c) := fun clear =>
    occupied init last owner bc clear (prior_room j young)
  refine ⟨young,present,?_⟩
  rcases last.window window with ⟨r,cr,loss⟩|⟨link,vac,_⟩
  · exact .inl (gap prior last reset cr loss.toGapDates)
  exact .inr ⟨link,vac,damage last hit cluster fun clear =>
    (congrArg j.U.L.present vac).mp (present clear) j.U.L.vacancy.empty⟩

end
end Gacs.Paper.Frontier.Cradle.Glass.Provenance
