module

public import Reset21.Pin
public import Gacs.Paper.Gap15.ClockDoomWatch
public import Gacs.Paper.Gap15.Margin

/-! As in ClockDoomTrace and ClockDoomWatch, now using the full
attribution budget to pay for the elapsed observation. -/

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


structure LongSpan (j : Stage p e) (o : ℤ) (a b : Time) : Prop where
  funded : Gap15.funded j.s
  row : members j.r j.h o a
  start : closedRow j o (atTime j.h a)
  cold : coldRow j o a
  columns : ∀ k < j.s.Q, Locus.Column j.A (Nineteen.place j.s o k) a b
  budget : byTime j.s a b (budgetJ j.s)
  slack : stopAt j.s+budgetJ j.s < j.s.U-1

namespace LongSpan
variable (q : LongSpan j o a b)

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

end LongSpan

theorem longWatch {c : Time} (f : Gap15.funded j.s) (dry : j.rimClear o u b)
    (paid : u+2*j.s.high < a) (endAt : c ≤ b) (cap : c ≤ a+attribSpan j.s)
    (row : members j.r j.h o a) (start : closedRow j o (atTime j.h a))
    (cold : coldRow j o a) : LongSpan j o a c ∧ j.pitchGuard o a c := by
  have warm : u+j.s.high < a :=
    lt_of_le_of_lt (add_le_add le_rfl (by rw [two_mul];exact le_self_add)) paid
  have ready : j.s.high ≤ a := le_add_self.trans warm.le
  have localCheck (k : ℕ) (on : k < j.s.Q) (v : Time) (h : v ∈ Set.Icc a c) :
      guard j.M j.h (Nineteen.place j.s o k) v true :=
    dry _ (j.rim_self on) _ (warm.trans_le h.1) (h.2.trans endAt)
  have col (k : ℕ) (on : k < j.s.Q) : Column j.A (Nineteen.place j.s o k) a c := by
    refine ⟨j.ground,rfl,rfl,rfl,ready,?_,?_⟩
    · intro v h _
      have test := localCheck k on v ⟨h.1.le,h.2⟩
      exact ⟨⟨fun _ l => False.elim ((ready.trans_lt h.1).not_ge l),fun _ => test⟩,test⟩
    intro side v h
    exact j.rim_view dry (j.rim_side on side) (not_le.mpr (paid.trans_le h.1)) (h.2.trans endAt)
  have ample : stopAt j.s + budgetJ j.s < j.s.U-1 :=
    f.safeAge (by unfold lossJ;omega)
  exact ⟨⟨f,row,start,cold,col,within_J cap,ample⟩,localCheck⟩
end Doom


end Stage

end
end Gacs.Paper.Frontier
