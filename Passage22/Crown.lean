module

public import Passage22.Pin

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Crown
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

variable {g : Goal} {j : MachineStage g} {o x y X : ℤ} {a b t v u w h r l z c : Time}
    {i m n k q D : ℕ} {e : j.New}
/-- On the intact prefix up to the first terminal reading the row remains
in one period. The hot entry pays for any retreat before thawing. -/
theorem crown (strip : j.Intact o a b) (ab : a ≤ b)
    (hot : ∀ i < j.s.Q, 20000000002 < Phase.phase j (Nineteen.place j.s o i) a)
    (pre : ∀ t ∈ Set.Ico a b, ∀ i < j.s.Q, (stateRow j.r j.h o t i).age.val < j.s.U-1) :
    members j.r j.h o b := by
  have nonzero (i : ℕ) (on : i < j.s.Q) :
      0 < (stateRow j.r j.h o b i).age.val := by
    let x := Nineteen.place j.s o i
    let P (s : j.L.S) := 0 < (j.r.state s).age.val
    have initial : P (j.h x a) := lt_trans (by decide : 0 < 20000000002)
      ((hot i on).trans_le (min_le_left _ _))
    by_contra bad
    obtain ⟨v,av,vb,sw,off,ok⟩ := Seventeen.firstExit
      j.ground.regular.right j.ground.regular.finite ab initial bad
    have z : (stateRow j.r j.h o v i).age.val = 0 :=
      Nat.eq_zero_of_not_pos off
    have late : EarlyStrip.margin j a < v := by
      by_contra! early
      have run : MemberRun j.A x a v :=
        ⟨j.ground,av.le,fun t h => ((strip.held t ⟨h.1,h.2.trans vb⟩).2 i on).2,
          fun _ h => strip.safe i on _ ⟨h.1,h.2.trans vb⟩⟩
      have span : v ≤ a+10000000000*j.s.high := early.trans (add_le_add_right
        (mul_le_mul_of_nonneg_right (by norm_num : (2820:Time) ≤ 10000000000) zero_le) _)
      have back := Phase.priorPiece run span
      have none : Phase.phase j x v = 0 := by
        change min (stateRow j.r j.h o v i).age.val _ = 0
        rw [z, Nat.min_eq_left (Nat.zero_le _)]
      rw [none,zero_add] at back
      exact (hot i on).not_ge back
    obtain ⟨w,stamp,next,_⟩ := Thirteen.prior j.ground.regular.finite
      (zero_le.trans_lt av) sw
    have now := j.cohort_resident (strip.held v ⟨av.le,vb⟩) on
    have deep := EarlyStrip.deep late
    obtain ⟨here,lag,paid⟩ := j.late_prior strip.dry deep vb now next
    obtain ⟨_,guard⟩ := j.clear_view strip.dry _ _ deep vb now v le_rfl
      (lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered))
    obtain ⟨u,wu,uv,_,_,hit⟩ := observation j.ground.tests j.ground.regular.right
      j.ground.regular.finite stamp next here guard
    have early : u < v := (lt_add_of_pos_right _ (by
      have := j.M.P.pos; positivity : 0 < j.M.P.lower/4)).trans_le uv
    have h : w ∈ Set.Ico a b := ⟨le_self_add.trans paid.le,next.1.trans_le vb⟩
    have old := j.cohort_resident (strip.held w ⟨h.1,h.2.le⟩) on
    have cold := j.cohort_cold strip.dry strip.safe strip.held (EarlyStrip.old late lag) h.2.le old
    have head := (j.data_eq (throughout j.ground.regular.right next wu.le early) 0).1
    have valid : eligible (headAt j.r j.h ⟨x,u⟩)
        (noSplitWait (Control.cells (j.inputAt x u))) := by
      rw [head]
      exact ⟨old.1,cold,.inl (ok w h.1 next.1),pre w h i on,.inr ((strip.held w ⟨h.1,h.2.le⟩).2 i on).2⟩
    obtain ⟨_,_,step⟩ := j.running_step 0 (j.physical _ _ _ hit) valid now
    have pos : 0 < (headAt j.r j.h ⟨x,w⟩).age.val := ok w h.1 next.1
    change (headAt j.r j.h ⟨x,v⟩).age.val = 0 at z
    rcases step with ⟨h₁,_⟩|⟨h₁,_⟩|⟨h₁,_⟩ <;>
      simp only [Twenty.age,zero_mul,add_zero,head] at h₁ <;> omega
  have row := strip.held b ⟨ab,le_rfl⟩
  refine ⟨row.1,⟨row.1.1,?_⟩,row.2⟩
  intro i g
  rcases (row.1.1.2 _ g).2.2.1 with m|m
  · exact m.1
  rcases m.crossing with h|h
  · exact ((nonzero i (Nat.lt_of_succ_lt g)).ne' h.2.1).elim
  exact ((nonzero _ g).ne' h.2.1).elim
end
end Gacs.Paper.Frontier.Cradle.Glass.Crown
