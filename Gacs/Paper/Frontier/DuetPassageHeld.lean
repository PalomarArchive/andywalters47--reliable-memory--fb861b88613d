module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetPassageAim

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

variable {s : Six.Schedule (completed e).window} {d f : ℕ}
variable {scar : Fin 2 → ℕ}

open Seventeen.Locus Gap15 Cradle.Splice

open Stage.Doom
variable {a b c w z : Time}

open Cradle Cradle.Glass Ribbon Start.LiftSlot RS
variable {o : ℤ} {dye : Bool}

variable {y : ℤ} {l : Fin 3}

namespace FirstInk
variable {x X : ℤ} {p q : Time} {n : ℕ}

open Ridge Ridge.Barrier
variable {O : ℤ} {D : Bool}


open Stage.RecoveryWindow


open Spread
variable {m : ℕ} {dir : Bool}


namespace Spine

variable {y : ℤ}

namespace Passage
open Seventeen.Locus

/-- An old member continuously held in any part of the cleared
strip must have seen a genuine neighbor on each interior side. -/
theorem meet (L : Lane (g:=g) j o x a b) (R : Lane (g:=g) j o (near j.A x D) a b)
    (aw : a ≤ w) (space : w+3200500*j.s.high ≤ v) (done : v ≤ b)
    (inside : ∀ z ∈ Set.Icc w v, ¬endCell D (atCell j.A ⟨x,z⟩).toHead)
    (left : ∀ z ∈ Set.Icc w v, belonging j.A o x z) :
    ∃ c, w+100*j.s.high ≤ c ∧ c ≤ w+3200500*j.s.high ∧ joining (g:=g) j o x D c := by
  have slack : w+100*j.s.high+3200300*j.s.high ≤ w+3200500*j.s.high := by
    rw [add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have run := L.run aw (le_self_add.trans space) done (fun z h => (left z h).2)
  obtain ⟨c,clock,met⟩ := Slow.contact_in (dir:=D)
    (L.covered.narrow aw done) run le_self_add (slack.trans space)
    (fun z h => inside z ⟨le_self_add.trans h.1,h.2.trans (slack.trans space)⟩)
  have wc := le_self_add.trans clock.1
  have cv := clock.2.trans (slack.trans space)
  exact ⟨c,clock.1,clock.2.trans slack,
    homePeer R ⟨aw.trans wc,cv.trans done⟩ (left c ⟨wc,cv⟩) (inside c ⟨wc,cv⟩) met,met⟩

/-- To keep a meeting it suffices to be able to reject one final
departing switch from the adjoining life. -/
def warrant (j : MachineStage g) (o x : ℤ) (D : Bool) (w v : Time) :=
  ∀ c ∈ Set.Icc w v, belonging j.A o (near j.A x D) c →
    (∀ r ∈ Set.Icc c v, stands (g:=g) j o (near j.A x D) D w r →
      MemberRun j.A (near j.A x D) c r) →
    MemberRun j.A (near j.A x D) c v

theorem heldBy (L : Lane (g:=g) j o x a b) (R : Lane (g:=g) j o (near j.A x D) a b)
    (start : beginRim j.s a ≤ w) (space : w+3200500*j.s.high ≤ v) (done : v ≤ b)
    (way : aimed j.s o x D n) (far : 21 ≤ n)
    (law : warrant (g:=g) j o x D w v) (on : belonging j.A o x v) :
    joining (g:=g) j o x D v := by
  have aw := le_self_add.trans start
  have wv := le_self_add.trans space
  have old (left : ∀ z ∈ Set.Icc w v, belonging j.A o x z) :
      joining (g:=g) j o x D v := by
    obtain ⟨c,warm,time,hit⟩ := meet L R aw space done
      (fun z h => way.notEnd (left z h)) left
    have wc := le_self_add.trans warm
    have cv := time.trans space
    have run := L.run aw wv done (fun z h => (left z h).2)
    have kept := law c ⟨wc,cv⟩ hit.1 (fun r q sh =>
      prevent R start warm q.1 (q.2.trans done) (run.during le_rfl (wc.trans q.1) q.2) sh hit)
    exact ⟨stillHere kept hit.1,meetingKept R start warm cv done run kept hit.1 hit.2⟩
  rcases L.story (start.trans wv) done on with past|⟨u,t,dir,birth⟩
  · exact old fun _ h => past _ ⟨start.trans h.1,h.2⟩
  rcases le_total t w with before|after
  · exact old fun _ h => birth.kept _ ⟨before.trans h.1,h.2⟩
  have eq := direction L way far done birth
  subst dir
  have giver := birth.parent (j.table (Sprout.funds j)) (L.scan done)
  have restore : Restored j.A x D u t v :=
    ⟨birth.prior,birth.early,birth.change,birth.grant,birth.latest,fun z h => (birth.kept z h).2⟩
  have first := (restore.parent j.ground (j.protocol (Sprout.funds j))
    L.covered (le_self_add.trans_lt (birth.first.trans birth.prior)) (birth.latest.trans done)).1
  have opening := stillHere first giver
  have kept : MemberRun j.A (near j.A x D) t v := by
    apply law t ⟨after,birth.latest⟩ opening
    intro r q sh
    have part := carryGift L R (q.2.trans done) (birth.earlier q.1 q.2) giver
      (fun z h => sh z ⟨after.trans h.1,h.2⟩)
    exact part.during birth.prior.le q.1 le_rfl
  exact ⟨stillHere kept opening,grantLink L R done birth ⟨birth.latest,le_rfl⟩ (first.paste kept).live⟩

end Passage

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

