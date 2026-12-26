module

public import Gacs.Paper.Frontier.ReceiptDrainRead

/-! §18.1. Local alternatives for a disabled sender or a receiving pitch. Only two observations about the local step will be needed. Their interpretation on the physical operands is separate. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Live.Mail Live.Mail.Drain
namespace ClearLine
variable {s : Level} {S D : Type} {A : Scene s S D} {lo hi u v t : Time}
  {axis : ℤ → ℤ} {takeAt : ℤ → S → Option Token}
  {p : Token} {q i : ℤ}

def lane (A : Scene s S D) (axis : ℤ → ℤ) (takeAt : ℤ → S → Option Token) (t : Time) : Lane :=
  fun i => takeAt i (A.h (axis i) t)

structure Turn (q i : ℤ) (x : Lane) (y : Option Token) : Prop where
  source : ∀ p, y = some p → x (i-1) = some p ∨
    (x i = some p ∧
      ((i < q+p.home ∧ x (i+1) ≠ some p) ∨
       (i = q+p.home ∧ x (i-1) ≠ none)))
  offer : ∀ p, x (i-1) = some p → i ≤ q+p.home →
    ∃ b, y = some b ∧ (b = p ∨ p.home < b.home)

structure Window (A : Scene s S D) (axis : ℤ → ℤ) (takeAt : ℤ → S → Option Token)
    (lo hi : Time) (q : ℤ) : Prop where
  run : ∀ i, 0 ≤ i → i < 2*q → MemberRun A (axis i) lo hi
  legal : ∀ t ∈ Set.Icc lo hi, ∀ i p, lane A axis takeAt t i = some p → Scope q i p
  step : ∀ i, 0 ≤ i → i < 2*q → ∀ u t, lo ≤ u → t ≤ hi →
    PhysicalRead A (axis i) u t →
    Turn q i (lane A axis takeAt u) (lane A axis takeAt t i)

local notation "L" => lane A axis takeAt
variable (b : Window A axis takeAt lo hi q)
include b

theorem result (valid : 0 ≤ i ∧ i < 2*q)
    (late : lo+2*A.M.P.upper ≤ t) (last : t ≤ hi) :
    ∃ u, lo ≤ u ∧ u < t ∧ t < u+2*A.M.P.upper ∧ Turn q i (L u) (L t i) := by
  obtain ⟨u,v,early,date,vt,call,out⟩ := latestCall (b.run _ valid.1 valid.2) late last
  have step := b.step _ valid.1 valid.2 u v early (vt.trans last) call
  have h : L t i = L v i := congrArg (takeAt i) out
  exact ⟨u,early,call.before.trans_le vt,date,h.symm ▸ step⟩

theorem rewind (valid : 0 ≤ i ∧ i < 2*q) (now : L t i = some p)
    (early : lo+A.M.P.upper ≤ u) (left : u ≤ t) (last : t ≤ hi)
    (other : L u i ≠ some p) :
    ∃ v, lo ≤ v ∧ v < t ∧ u < v + A.M.P.upper ∧ L v (i-1) = some p := by
  obtain ⟨v,w,_,wt,paid,call,off,on⟩ := arose (b.run _ valid.1 valid.2)
    (ack:=fun z => takeAt i z = some p) (le_self_add.trans early) other left last now
  have start := (lt_of_add_lt_add_right (early.trans_lt paid)).le
  have read := b.step _ valid.1 valid.2 _ _ start (wt.trans last) call
  exact ⟨v,start,call.before.trans_le wt,paid,(read.source _ on).resolve_right
    (fun h => off h.1)⟩
end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
