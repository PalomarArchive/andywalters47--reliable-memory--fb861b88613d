module

public import Renewal21.Grant
public import Gacs.Paper.Gap15.ClockDoomExpiry

/-! §16.4. After a retiring crest, every later matching member is
closed until a conversion. This is the clock trace with the conversion
test in place of its expiry budget. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 1100000

variable {s : Level} {a b t u v w : Time} {o x y : ℤ} {n k m l : ℕ}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)

open Gap15 Seventeen.Locus
namespace Doom
variable {j}

structure RetiredSpan (j : Stage p e) (o : ℤ) (a b : Time) : Prop where
  funded : Gap15.funded j.s
  row : members j.r j.h o a
  start : closedRow j o (atTime j.h a)
  cold : coldRow j o a
  columns : ∀ k < j.s.Q, Locus.Column j.A (Nineteen.place j.s o k) a b
  ban : ∀ t ∈ Set.Ioc a b, ¬j.physicalConversion o t

namespace RetiredSpan
variable (q : RetiredSpan j o a b)

include q

theorem traced (date : t ∈ Set.Icc a b) (now : belonging j.A o x t)
    (past : ∀ w ∈ Set.Ico a t, closedRow j o (atTime j.h w)) :
    ∀ u ∈ Set.Icc a t, belonging j.A o x u ∧ shut (j.r.state (j.h x u)) := by
  obtain ⟨k,on,rfl⟩ := aligned now
  let y := Nineteen.place j.s o k
  have orig := own q.row on
  have col := (q.columns k on).short date.2
  have live := stays_without_conversion q.funded col now
    (fun t d => q.ban t ⟨d.1,d.2.trans date.2⟩) past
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

end RetiredSpan

theorem closed_exit (f : Gap15.funded j.s) (dry : j.rimClear o u b)
    (paid : u+2*j.s.high < a) (time : a ≤ b)
    (ban : ∀ t ∈ Set.Ioc a b, ¬j.physicalConversion o t)
    (low : settled j.r j.h o b)
    (row : members j.r j.h o a) (start : closedRow j o (atTime j.h a))
    (cold : coldRow j o a) : False := by
  have warm : u+j.s.high < a :=
    lt_of_le_of_lt (add_le_add le_rfl (by rw [two_mul];exact le_self_add)) paid
  have ready : j.s.high ≤ a := le_add_self.trans warm.le
  have localCheck (k : ℕ) (on : k < j.s.Q) (v : Time) (h : v ∈ Set.Icc a b) :
      guard j.M j.h (Nineteen.place j.s o k) v true :=
    dry _ (j.rim_self on) _ (warm.trans_le h.1) h.2
  have col (k : ℕ) (on : k < j.s.Q) : Column j.A (Nineteen.place j.s o k) a b := by
    refine ⟨j.ground,rfl,rfl,rfl,ready,?_,?_⟩
    · intro v h _
      have test := localCheck k on v ⟨h.1.le,h.2⟩
      exact ⟨⟨fun _ l => False.elim ((ready.trans_lt h.1).not_ge l),fun _ => test⟩,test⟩
    intro side v h
    exact j.rim_view dry (j.rim_side on side) (not_le.mpr (paid.trans_le h.1)) h.2
  have span : RetiredSpan j o a b := ⟨f,row,start,cold,col,ban⟩
  have endAt := low.now
  have mid := own endAt.1 (half_in j.s)
  have late := (span.holds ⟨time,le_rfl⟩ _ mid.1 mid.2).1
  exact old_not_low (j:=j) (o:=o) (a:=b) late endAt.2

end Doom
end Stage
end
end Gacs.Paper.Frontier

