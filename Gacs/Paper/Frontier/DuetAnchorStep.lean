module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetAnchorGoal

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

theorem earnedFloor (s : Level) (a : Time) (n : ℕ) :
    beginRim s a ≤ earned s a n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans le_self_add

/-- A grant after the visited life requires a gap on the
recipient. Protection up to the grant's sample excludes it. -/
theorem futureGrant (R : Lane (g:=g) j o (near j.A x D) a b)
    (gift : Taken j.A (near j.A x D) (startRim j.s a) b o u z D)
    (ac : a ≤ c) (vb : v ≤ b)
    (inside : stands (g:=g) j o (near j.A x D) D c u) :
    warrant (g:=g) j o x D c v := by
  intro w paid present alive
  by_cases zw : z ≤ w
  · exact R.run (ac.trans paid.1) paid.2 vb
      (fun _ h => (gift.kept _ ⟨zw.trans h.1,h.2.trans vb⟩).2)
  have idle := (gift.grant.issued (gift.kept _ ⟨le_rfl,gift.latest⟩).2
    (j.protocol (Sprout.funds j)).heal).1
  have ban (r) (ur : u ≤ r) (rz : r < z) :
      ¬Seventeen.member j.A (near j.A x D) r := by
    unfold Seventeen.member
    change (j.A.F (j.A.h (near j.A x D) r)).kind ≠ .member
    rw [gift.grant.2.2.2 _ ⟨ur,rz⟩,idle]
    decide
  have wu := lt_of_not_ge fun p => ban _ p (lt_of_not_ge zw) present.2

  have run (r : Time) (wr : w ≤ r) (rv : r ≤ v) (ru : r ≤ u) :=
    alive r ⟨wr,rv⟩ (fun y date => inside y ⟨date.1,date.2.trans ru⟩)
  rcases le_total v u with k|k
  · exact run v paid.2 le_rfl k
  exact (ban u le_rfl gift.prior ((run u wu.le k le_rfl).live u ⟨wu.le,le_rfl⟩)).elim


/-- Every grant spends a level of the measured load of
this member. An initial life stops the recursion. -/
theorem anchorStep : AnchorStep := by
  intro g j o x a t b k D W stop aim active load
  induction k using Nat.strong_induction_on generalizing b x with
  | ind k ih =>
    intro v time here
    have space : earned j.s a k+3200500*j.s.high ≤ v := time.1
    have warm := earnedFloor j.s a k
    have early := warm.trans (le_self_add.trans space)
    have au : a ≤ earned j.s a k := le_self_add.trans warm
    have ab := au.trans ((le_self_add.trans space).trans time.2)
    have end' : b ≤ a+14000000000*j.s.high :=
      stop.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
    have L := aim.laneAt W le_rfl ab end'
    have inner : aimed j.s o (near j.A x D) D (k+20) := aim.next
    have R := inner.laneAt W le_rfl ab end'
    refine heldBy L R warm space time.2 aim (by omega) ?_ here
    rcases R.story (early.trans time.2) le_rfl active with old|⟨u,z,dir,gift⟩
    · intro c paid _ _
      exact R.run (au.trans paid.1) paid.2 time.2 (fun _ e =>
        (old _ ⟨warm.trans (paid.1.trans e.1),e.2.trans time.2⟩).2)
    have price := gift.price (R.scan le_rfl) (j.protocol (Sprout.funds j)) j.clearClock
    have before : a < z := le_self_add.trans_lt (gift.first.trans gift.prior)
    have debit := price.resolve_right (stop.trans_lt
      (add_lt_add before (beforeRelease j.s))).not_ge
    cases k with
    | zero => omega
    | succ m =>
      have same := direction R inner (by omega) le_rfl gift
      subst dir
      have parent := gift.parent (j.table (Sprout.funds j)) (R.scan le_rfl)
      exact futureGrant R gift au time.2 (ih m (by omega) ((gift.prior.le.trans gift.latest).trans stop)
        (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using inner) parent (by omega))

end Passage

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

