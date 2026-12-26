module

public import Gacs.Paper.Frontier.DuetGermFreeGoal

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

theorem funds (j : MachineStage g) : Gap15.funded j.s :=
  Gap15.affordable (s:=j.s) (room_of_width j.s (Assembly.receiver.room g))

/-- Every continuous live history ending as a germ is a germ
history with the same raw address, including after a capture. -/
theorem raw (r : Seventeen.Locus.Holding j.A x u v)
    (on : (j.data x v).kind = .germ) :
    (j.data x u).kind = .germ ∧ addrAt j.A ⟨x,u⟩ = addrAt j.A ⟨x,v⟩ := by
  let c := fun i => (j.cell (r.letters i)).2
  have run (i : ℕ) (l : i ≤ r.n) (present : (c i).kind = .germ) :
      (c 0).kind = .germ ∧ (c 0).core.val.addr = (c i).core.val.addr := by
    induction i with
    | zero => exact ⟨present,rfl⟩
    | succ i ih =>
      have trace := r.move i l
      have same : (c i).kind = (c (i+1)).kind := by
        rcases (j.table (funds j)).switch _ _ trace with keep|finish
        · exact keep.1
        exact (finish_survives finish trace.2.2).2.2.2.2.resolve_left
          (show (c (i+1)).kind ≠ .member by rw [present];decide)
      have prior := same.trans present
      obtain ⟨old,addr⟩ := ih (by omega) prior
      obtain ⟨_,_,call⟩ := j.side trace.1
      exact ⟨old,addr.trans (Pressure.captured call prior present).1.symm⟩
  have last : (c r.n).kind = .germ := by unfold c; rw [r.last]; exact on
  have pair := run _ le_rfl last
  unfold c at pair
  rw [r.first,r.last] at pair
  exact ⟨pair.1,congrArg Subtype.val pair.2⟩

theorem broken (c : Seventeen.Locus.Column j.A x a t)
    (seen : ∀ q ∈ Set.Icc a t, viewed j.A x q)
    (early : a+j.s.high < w) (time : v ∈ Set.Icc w t)
    (span : t ≤ a+reachSpan j.s)
    (first : Warm (g:=g) j x w) (young : Growing (g:=g) j x v n) :
    ¬Seventeen.Locus.Column.unbroken j.A x a v := by
  intro all
  have life : (atCell j.A ⟨x,v⟩).kind.live := by
    change (j.data x v).kind.live
    rw [young.1]
    trivial
  have live (z) (zm : z ∈ Set.Icc w v) :=
    (c.short time.2).old_live all (early.trans_le zm.1) zm.2 (j.table (funds j)) life
  rcases first with vac|high
  · exact (live w ⟨le_rfl,time.1⟩).1 vac
  obtain ⟨run⟩ := c.lifetime (z':=⟨x,v⟩) time.1 live early time.2
    (seen w ⟨le_self_add.trans early.le,time.1.trans time.2⟩) span
  have off : (j.data x v).kind ≠ .member := by rw [young.1];decide
  have later := (Cradle.Splice.meter j (funds j) run off).1
  rcases high.2 with localMember|large
  · exact Kind.noConfusion (localMember.symm.trans (raw run young.1).1)
  exact young.2.2.not_ge ((large.trans later).trans (Nat.le_add_right _ _))

end Sprout

end Ridge

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

