module

public import Gacs.Paper.Frontier.ReceiptTransitDate

/-! §18.1. Trace an active mobile stamp between successive leading posts. A fresh post away from the front itself certifies a strictly higher neighboring address at the observation. No age or fairness assumption on those observations. -/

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

def lamp (q i : ℤ) (x : Lane) :=
  (i+1 = q ∧ x (i-1) = none ∧
    (x (i+1) = none ∨ ∃ p, x (i+1) = some p ∧ p.home = 0)) ∨
    ∃ p, x (i+1) = some p ∧ p.home = i+1

def NoStart (A : Scene s S D) (axis : ℤ → ℤ) (takeAt : ℤ → S → Option Token)
    (lo hi : Time) (q : ℤ) :=
  ∀ u t, lo ≤ u → t ≤ hi → PhysicalRead A (axis (q-1)) u t →
    lane A axis takeAt u (q-1) = none →
    ¬ ∃ p, lane A axis takeAt t (q-1) = some p ∧ p.home = q-1

def Enabled (A : Scene s S D) (axis : ℤ → ℤ) (takeAt : ℤ → S → Option Token)
    (lo hi : Time) (q : ℤ) :=
  ∀ i, 0 ≤ i → i < q → ∀ u t, lo ≤ u → t ≤ hi →
    PhysicalRead A (axis i) u t → lane A axis takeAt u i = none →
    ((∃ p, lane A axis takeAt t i = some p ∧ p.home = i) ↔
      lamp q i (lane A axis takeAt u))

structure ReservedAt (A : Scene s S D) (axis : ℤ → ℤ) (takeAt : ℤ → S → Option Token)
    (hi : Time) (q : ℤ) (u : Time) (p : Token) : Prop where
  seen : lane A axis takeAt u (q-1) = some p
  call : ∃ t, t ≤ hi ∧ PhysicalRead A (axis (q-1)) u t ∧
    Respite q (q-1) (lane A axis takeAt u) (lane A axis takeAt t (q-1))

def Charges (A : Scene s S D) (axis : ℤ → ℤ) (takeAt : ℤ → S → Option Token)
    (lo hi : Time) (q : ℤ) :=
  ∀ p u v, lo ≤ u → ReservedAt A axis takeAt hi q u p →
    ReservedAt A axis takeAt hi q v p → v < u+2450*q.toNat*A.M.P.upper

def Chain (i : ℤ) (x : Lane) (p : Token) :=
  x (i-1) = some p ∨ ∃ b, x (i+1) = some b ∧ p.home < b.home

local notation "L" => lane A axis takeAt
variable {w : Time} (run : Service A axis takeAt lo hi q)
    (flame : Enabled A axis takeAt lo hi q)
include run flame

variable {t₀ : Time} (start : lo ≤ t₀)
    (full : NoStart A axis takeAt t₀ hi q)
include start full

theorem originOf (valid : 0 ≤ i ∧ i < 2*q)
    (early : t₀ ≤ u) (last : t ≤ hi) (observe : PhysicalRead A (axis i) u t)
    (now : L t i = some p) (moving : i < q+p.home) :
    Chain i (L u) p ∨
    (L u i = some p ∧ (L u (i+1) ≠ some p ∨ (i = q-1 ∧ ReservedAt A axis takeAt hi q u p))) := by
  have left := start.trans early
  rcases (run.step _ valid.1 valid.2 _ _ left last observe).causes with act|⟨off,side,b,tag,loc⟩|hold
  · rcases act.source p now with prev|⟨old,⟨_,r⟩|⟨endAt,_⟩⟩
    · exact .inl (.inl prev)
    · exact .inr ⟨old,.inl r⟩
    exact False.elim (moving.ne endAt)
  case inr.inr =>
    rw [hold.atHead] at observe now
    have atHead := hold.atHead
    subst i
    have current := hold.stays.symm.trans now
    exact .inr ⟨current,.inr ⟨rfl,current,t,last,observe,hold⟩⟩
  rw [Option.some.inj (tag.symm.trans now)] at loc
  rcases (flame _ valid.1 side _ _ left last observe off).mp ⟨p,now,loc⟩ with edge|⟨c,h,pos⟩
  · have eq : i = q-1 := by omega
    rw [eq] at observe off now loc
    exact False.elim (full u t early last observe off ⟨p,now,loc⟩)
  exact .inl (.inr ⟨c,h,by omega⟩)

theorem changed (valid : 0 ≤ i ∧ i < 2*q) (now : L t i = some p)
    (early : t₀+A.M.P.upper ≤ u) (left : u ≤ t) (last : t ≤ hi)
    (other : L u i ≠ some p) (moving : i < q+p.home) :
    ∃ v, t₀ ≤ v ∧ v < t ∧ u < v + A.M.P.upper ∧ Chain i (L v) p := by
  obtain ⟨v,w,_,wt,paid,call,off,on⟩ := arose (run.run _ valid.1 valid.2)
    (ack:=fun z => takeAt i z = some p) (start.trans (le_self_add.trans early)) other left last now
  have st := (lt_of_add_lt_add_right (early.trans_lt paid)).le
  exact ⟨v,st,call.before.trans_le wt,paid,(originOf run flame start full valid st (wt.trans last)
    call on moving).resolve_right (fun h => off h.1)⟩
end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime



