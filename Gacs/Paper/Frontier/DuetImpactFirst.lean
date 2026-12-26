module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetImpactRoot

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


namespace Impact
open Seventeen.Locus
variable {O : ℤ} {D : Bool}

/-- Read the input of the first conversion on the unbroken
part of the returned path. The date is in the real history,
rather than an index in an abstract sequence of switches. -/
theorem firstMember
    (root : Seventeen.Locus.Column j.A x a b)
    (observed : ∀ v ∈ Set.Icc a b, viewed j.A x v)
    (old : Seventeen.Locus.Column.unbroken j.A x a b)
    (mem : belonging j.A o x b)
    (wait : a+j.s.high < c) (date : c ≤ b)
    (off : (atCell j.A ⟨x,c⟩).kind ≠ .member) :
    ∃ v ∈ Set.Icc c b, (atCell j.A ⟨x,v⟩).kind.live ∧ (atCell j.A ⟨x,v⟩).kind ≠ .member ∧
      (atCell j.A ⟨x,v⟩).age.val = j.s.U-1 ∧
      Twelve.colony x (atCell j.A ⟨x,v⟩).toHead = o := by
  have law := j.table (Sprout.funds j)
  have along := initial_segment root law old mem wait date
  let I := fun s => (j.A.F s).kind ≠ .member
  obtain ⟨w,cw,wb,sw,has,prev⟩ := Seventeen.firstExit (x:=x) (P:=I)
    j.ground.regular.right j.ground.regular.finite date off (fun h => h mem.2)
  obtain ⟨p,fire,pair,_⟩ := Thirteen.prior j.ground.regular.finite (zero_le.trans_lt cw) sw
  let v := max c p
  have cv : c ≤ v := le_max_left _ _
  have vw : v < w := max_lt cw pair.1
  have vb := vw.le.trans wb
  have eq : j.h x v = j.h x p := throughout j.ground.regular.right pair (le_max_right _ _) vw
  have held : heldFrom j.A o v ⟨x,b⟩ :=
    ⟨vb,mem,fun k d => along.2.2 k ⟨cv.trans d.1,d.2⟩⟩
  have present := (j.ground.letters _ (held.2.2 v ⟨le_rfl,vb⟩)).1
  change j.M.L.present (j.h x v) at present
  rw [eq] at present
  have ac := le_self_add.trans wait.le
  have vis := (observed w ⟨ac.trans cw.le,wb⟩ w le_rfl
    (lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered))).2
  obtain ⟨q,_,_,_,same,act⟩ := observation j.ground.tests j.ground.regular.right
    j.ground.regular.finite fire pair present vis
  have change : liveChange j.A (j.h x v) (j.h x w) :=
    ⟨⟨_,same.trans eq.symm,act⟩,held.2.2 _ ⟨le_rfl,vb⟩,along.2.2 w ⟨cw.le,wb⟩⟩
  have no := prev v cv vw
  have cut := Seventeen.Locus.converts (a':=atCell j.A ⟨x,v⟩)
    (b':=atCell j.A ⟨x,w⟩) no (not_not.mp has) (law.switch _ _ change)
  exact ⟨v,⟨cv,vb⟩,held.2.2 v ⟨le_rfl,vb⟩,no,cut.1,held.colony root law (wait.trans_le cv) le_rfl
    (observed b ⟨ac.trans date,le_rfl⟩)⟩
end Impact


end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

