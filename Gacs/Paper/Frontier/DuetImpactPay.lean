module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetImpactExposure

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

/-- A high nonmember at a protected address cannot be a
fresh writer. The local peak times the uninterrupted prefix. -/
theorem stillPaid (ed : Edition (g:=g) j o i a w t)
    (date : q ∈ Set.Icc w t)
    (old : (j.data (pitch j o i) q).kind.live)
    (other : (j.data (pitch j o i) q).kind ≠ .member)
    (high : Rain.base j.s ≤ posAge j (pitch j o i) q) :
    Rain.base j.s + 8000*j.s.Q ≤ posAge j (pitch j o i) q := by
  let x := pitch j o i
  have site : i < j.s.Q := by have := ed.right;unfold Twelve.center at *;omega
  have near (u : ℕ) : Near j.s x x u := ⟨0,by simp,by simp⟩
  obtain ⟨cs,view,lead,_⟩ := ed.stretch.sc x (near _)
  have began := date.1
  have aw : a ≤ w := le_self_add.trans ed.stretch.start.le
  have col := sectionOf (j:=j) cs aw date.2
  have mature : Mature (atCell j.A ⟨x,q⟩) (15000000*j.s.Q) := by
    refine ⟨old,other,?_⟩
    change j.s.U-1 ≤ posAge j x q + _
    unfold Rain.base at high
    unfold x
    omega
  have charge : 15000000*j.s.Q ≤ lossJ j.s := by
    unfold lossJ budgetJ
    rw [show attribUnits=846302829 by decide]
    omega
  have fee := ed.stretch.span x (near _) q date.2 (ed.old (near _) date mature) mature
  have span := fee.trans (add_le_add aw le_rfl)
  have funds := Sprout.funds j
  have intact := col.old_unbroken (j.table funds) j.orders span mature charge
  have live (y : Time) (range : y ∈ Set.Icc w q) : (j.data x y).kind.live := by
    by_contra dead
    obtain ⟨v,after,vt,sw,bad,_⟩ := Seventeen.firstExit
      (P:=fun z => (j.cell z).2.kind.live) (x:=x) j.ground.regular.right
      j.ground.regular.finite range.1 (lead w ⟨aw,le_rfl⟩) dead
    exact bad (intact v ⟨after,vt.trans range.2⟩ sw)
  let I := fun z : j.L.S => (j.cell z).2.kind ≠ .member →
    Rain.base j.s + 8000*j.s.Q ≤ (j.cell z).2.core.val.age.val
  suffices final : I (j.h x q) from final other
  by_contra lost
  obtain ⟨t,after,finish,fired,fail,good⟩ := Seventeen.firstExit
    (x:=x) (P:=I) j.ground.regular.right j.ground.regular.finite began
      (fun _ => ed.poll i site) lost
  have seen := view t ⟨aw.trans after.le,finish.trans date.2⟩
  obtain ⟨z,act⟩ := Cradle.Splice.capture (a:=w) j x (fun v l => live v ⟨l.1,l.2.trans finish⟩)
    seen after fired
  have late := max_lt after act.before
  have eq : j.h x (max w z) = j.h x z := act.held _ (le_max_right _ _) late
  have prior : I (j.h x z) := eq ▸ good _ (le_max_left _ _) late
  have used : (j.data x z).kind.live := by
    unfold Stage.data; rw [←eq]
    exact live _ ⟨le_max_left _ _,late.le.trans finish⟩
  have new := live _ ⟨after.le,finish⟩
  apply fail
  intro endKind
  have before : (j.data x z).kind ≠ .member := by
    have step := Gap15.Table.vertical act.called used new
    rcases (j.table funds).switch _ _ step with same|cut
    · exact fun e => endKind (same.1.symm.trans e)
    have k := (finish_survives cut new).2.2.2.2.resolve_left endKind
    exact fun e => endKind (k.symm.trans e)
  exact (prior before).trans (Cradle.Splice.debit (j.physical _ _ _ act.called) used new before endKind).1
end Impact


end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

