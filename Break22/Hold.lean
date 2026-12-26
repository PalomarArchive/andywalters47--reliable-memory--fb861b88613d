module

public import Break22.Pin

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

namespace HoldTest

theorem hold (safe : j.pitchGuard o a t)
    (first : ∀ v ∈ Set.Icc a (a+3*j.s.high), Nineteen.cohort j.r j.h o v)
    (ban : ¬departure j o a t) :
    ∀ v ∈ Set.Icc a t, Nineteen.cohort j.r j.h o v := by
  have fund := Sprout.funds j
  let P := fun c : Config ℤ j.L.S => Nineteen.cohort j.r (fun z _ => c z) o 0
  intro v date
  refine row_induction (g:=j.h) j.gridline P ?_ date
  intro b atB seen
  change ∀ z ∈ Set.Ico a b, Nineteen.cohort j.r j.h o z at seen
  change Nineteen.cohort j.r j.h o b
  rcases le_or_gt b (a+3*j.s.high) with soon|past
  · exact first b ⟨atB.1,soon⟩
  have span : a < b := le_self_add.trans_lt past
  have warm : a+2*j.s.high ≤ b :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 3) zero_le) _).trans past.le
  have sur (k : ℕ) (ok : k < j.s.Q) : Seventeen.member j.A (Nineteen.place j.s o k) b := by
    let y := Nineteen.place j.s o k
    have stay (w : Time) (h : w ∈ Set.Ico a b) : Seventeen.member j.A y w := (seen w h).2 k ok |>.2
    by_contra gone
    have sw : switch j.h y b := by
      let M := fun z => (j.A.F z).kind = .member
      obtain ⟨c,ac,cb,sw,absent,_⟩ := firstExit (x:=y) (P:=M)
        j.ground.regular.right j.ground.regular.finite span.le (stay _ ⟨le_rfl,span⟩) gone
      have eq := le_antisymm cb (le_of_not_gt fun h => absent (stay c ⟨ac.le,h⟩))
      exact eq ▸ sw
    obtain ⟨q,call,here⟩ := Stage.outgoing (j:=j) (x:=y) span (safe k ok b atB) sw stay
    have aq : a+2*j.s.high < q := by
      have h := past.trans call.short
      rw [show a+3*j.s.high = a+2*j.s.high+j.s.high by ring] at h
      exact lt_of_add_lt_add_right h
    have dateQ : q ∈ Set.Ico a b := ⟨le_self_add.trans aq.le,call.before⟩
    have row := seen q dateQ
    have atHome : belonging j.A o y q := Sprout.stamped row ok
    have no := covered_cut (i:=j.inputAt y q) here (j.cohort_read ok row (safe k ok q ⟨dateQ.1,call.before.le.trans atB.2⟩))
    rcases Seventeen.departure (j.physical (atTime j.h q) y _ call.called) here gone with loss|⟨_,_,bill⟩
    · exact ban ⟨b,past,atB.2,seen,k,ok,q,aq,sw,call,atHome,gone,loss⟩
    rcases bill with purge|mark
    · exact no (.inr (.inr (.inl purge)))
    exact no (.inr (.inr (.inr (.inl mark))))
  have run (i : ℕ) (h : i < j.s.Q) : MemberRun j.A (Nineteen.place j.s o i) a b := by
    refine ⟨j.ground,span.le,?_,fun w e => safe i h w ⟨e.1,e.2.trans atB.2⟩⟩
    rintro w ⟨l,r⟩
    rcases r.eq_or_lt with rfl|d
    · exact sur _ h
    exact ((seen w ⟨l,d⟩).2 i h).2
  have lives (i : ℕ) (h : i < j.s.Q) : (stateRow j.r j.h o b i).kind.live := by
    have m : (stateRow j.r j.h o b i).kind = .member := sur i h
    rw [m];trivial
  have bond (i : ℕ) (h : i+1 < j.s.Q) :
      siblings (stateRow j.r j.h o b i) (stateRow j.r j.h o b (i+1)) true := by
    have link := j.glue_at (r:=true) fund (run i (Nat.lt_of_succ_lt h))
      (by rw [(j.pitch_next o i).1];exact run _ h) warm
      (fun t y => by rw [(j.pitch_next o i).1];exact (seen _ y).1.1.2 i h)
    rw [(j.pitch_next o i).1] at link
    exact link
  refine ⟨⟨⟨lives,bond⟩,?_⟩,fun i h => ⟨(j.ground.letters _ (lives i h)).1,sur i h⟩⟩
  intro i h
  exact ((run i h).fixed (j.table fund)).trans ((seen _ ⟨le_rfl,span⟩).1.2 i h)

end HoldTest
end
end Gacs.Paper.Frontier.Cradle.Glass.Phase
