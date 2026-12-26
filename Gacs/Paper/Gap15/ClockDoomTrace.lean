module

public import Gacs.Paper.Gap15.ClockDoomMove

/-! G · §16.4 → §20.2. Trace every surviving member back to the same doomed site through every write. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}

open Fifteen Gap15
namespace Doom

open Seventeen.Locus
variable {j}


structure Span (j : Stage p e) (o : ℤ) (a b : Time) : Prop where
  funded : Gap15.funded j.s
  row : members j.r j.h o a
  start : closedRow j o (atTime j.h a)
  cold : coldRow j o a
  columns : ∀ k < j.s.Q, Locus.Column j.A (Nineteen.place j.s o k) a b
  budget : byTime j.s a b (24*j.s.Q)
  slack : stopAt j.s+24*j.s.Q < j.s.U-1

namespace Span
variable (q : Span j o a b)

include q

theorem traced (date : t ∈ Set.Icc a b) (now : belonging j.A o x t)
    (past : ∀ w ∈ Set.Ico a t, closedRow j o (atTime j.h w)) :
    ∀ u ∈ Set.Icc a t, belonging j.A o x u ∧ shut (j.r.state (j.h x u)) := by
  obtain ⟨k,on,rfl⟩ := aligned now
  let y := Nineteen.place j.s o k
  have orig := own q.row on
  have col := (q.columns k on).short date.2
  have live := stays q.funded col now (date.2.trans q.budget) q.slack past
  let P := fun c => Twelve.origin y (j.r.state c).toHead = o ∧ (j.r.state c).kind = .member ∧
    shut (j.r.state c)
  have init : P (j.h y a) := ⟨orig.1,orig.2,q.start y orig.1 orig.2⟩
  intro u au
  suffices P (j.h y u) from ⟨⟨this.1,this.2.1⟩,this.2.2⟩
  by_contra bad
  obtain ⟨v,av,vu,sw,no,early⟩ := firstExit (P:=P) j.ground.regular.right
    j.ground.regular.finite au.1 init bad
  have tv := vu.trans au.2
  have prev (w : Time) (g : w ∈ Set.Ico a v) : belonging j.A o y w :=
    ⟨(early w g.1 g.2).1,(early w g.1 g.2).2.1⟩
  have step := continuation q.start q.cold (fun w g => past w ⟨g.1,g.2.trans_le tv⟩)
    av sw (col.check v ⟨av,tv⟩ sw).2 prev (live v ⟨av,tv⟩ sw)
  exact no ⟨step.1.1,step.1.2,step.2.1⟩

theorem holds (date : t ∈ Set.Icc a b) : closedRow j o (atTime j.h t) := by
  refine row_induction j.gridline (closedRow j o) ?_ date
  intro v time past y loc mem
  exact (q.traced time (x:=y) ⟨loc,mem⟩ past v ⟨time.1,le_rfl⟩).2

end Span
end Doom


end Stage

end
end Gacs.Paper.Frontier
