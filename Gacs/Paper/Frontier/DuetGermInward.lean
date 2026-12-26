module

public import Gacs.Paper.Frontier.DuetGermNeighbor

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
open Fifteen Seventeen
namespace Ridge
variable {x X O Y : ℤ} {D : Bool} {p q : Time}

variable {τ : ℕ → Time}

namespace Sprout
open Time19.Chase
variable {n : ℕ}

/-- Either use the latest donor directly, or read the inward
support at the interruption of the Purge countdown. -/
theorem inward : Inward := by
  intro g j x a w t v n c seen early time span first young
  obtain ⟨u,b,wu,ub,bv,before,act,hold,sleep,active⟩ := last c seen early time span first young
  have wb := wu.trans ub
  have run := earlier c seen early time span young wb.le active
  obtain ⟨germ,same,pos,up,short⟩ := run b ⟨le_rfl,bv⟩
  obtain ⟨d,side,kind,coord,age⟩ := donor c (le_self_add.trans (early.trans wu).le)
    (ub.le.trans (bv.trans time.2)) act hold sleep germ pos
  have point (y : Time) (eq : addrAt j.A ⟨x,y⟩ = addrAt j.A ⟨x,v⟩) :
      Thirteen.outward (atCell j.A ⟨x,y⟩) (!d) := by
    have e := eq.trans same.symm
    change (if !d then center j.s < addrAt j.A ⟨x,y⟩ else addrAt j.A ⟨x,y⟩ < center j.s)
    rw [e]
    exact side
  have safe (y) (r : y ∈ Set.Icc u v) : (j.data x y).kind ≠ .member := by
    rcases le_or_gt b y with l|l
    · rw [(run y ⟨l,r.2⟩).1]; decide
    unfold Stage.data
    rw [show j.h x y = j.h x u from hold y ⟨r.1,l⟩]
    exact fun h => Kind.noConfusion (sleep.symm.trans h)
  have large := young.2.1
  have small := young.2.2
  rcases le_or_gt v (b+266*j.s.high) with hi|hi
  · refine ⟨d,u,wu,ub.le.trans bv,?_,point v rfl,safe,coord.trans ?_,kind,?_,?_⟩
    · calc
        v ≤ u + j.s.high + 266*j.s.high := hi.trans (add_le_add_left before.le _)
        _ = _ := by ring
    · rw [same]
    · have := short hi
      omega
    · omega
  obtain ⟨z,ez⟩ := exists_add_of_le (le_add_self.trans hi.le : 266*j.s.high ≤ v)
  rw [add_comm] at ez
  have bz : b ≤ z := le_of_add_le_add_right (hi.le.trans ez.le)
  have zv : z ≤ v := le_self_add.trans ez.ge

  have vis (y) (l : z ≤ y) (r : y ≤ v) :=
    seen y ⟨le_self_add.trans (early.le.trans (wb.le.trans (bz.trans l))),r.trans time.2⟩
  have good : IntervalChecks j.A.M j.A.h x z v := by
    refine ⟨c.ground.tests,c.ground.regular.right,c.ground.regular.finite,
      fun y l r => (c.ground.letters _ (active y ⟨bz.trans l,r⟩)).1,fun y l r => ?_⟩
    exact (vis y l r y le_rfl (lt_add_of_pos_right _ (by
      rw [c.high]; exact (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1))).2
  obtain ⟨y,l,r,off⟩ := (actualPurge j).interrupt good (by rw [c.high]; exact ez.ge)
  obtain ⟨k,m,p,prior,near⟩ := run y ⟨bz.trans l,r⟩
  have close : v ≤ y+266*j.s.high := ez.le.trans (add_le_add_left l _)
  have cost := near close
  have low : posAge j x y+1 < j.s.U := by unfold Rain.base at small; omega
  obtain ⟨loc,on,L,R⟩ := neighbor (atCell j.A ⟨x,y⟩)
    (atCell j.A ⟨Gap15.near j.A x d,y⟩) k (point y m) p low (by
      intro un
      apply (contact (A:=j.A) (x:=x) (t:=y) (j:=d) _).1
      by_contra missing
      exact off ⟨d,⟨active y ⟨bz.trans l,r⟩,missing,un⟩,
        Or.inr (.inl (show (j.data x y).kind ≠ .member by rw [k];decide))⟩)
  change posAge j x y ≤ posAge j (Gap15.near j.A x d) y+1 at L
  change posAge j (Gap15.near j.A x d) y ≤ posAge j x y+1 at R
  refine ⟨d,y,wb.trans_le (bz.trans l),r,close.trans (by gcongr;norm_num),
    point v rfl,fun q h => safe _ ⟨ub.le.trans (bz.trans (l.trans h.1)),h.2⟩,
    loc.trans ?_,on,?_,?_⟩
  · exact congrArg (· + sign d) m
  · omega
  · omega

end Sprout

end Ridge

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

