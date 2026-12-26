module

public import Gacs.Paper.Frontier.ReceiptTransitFull

/-! §18.1. In the waiting suffix a sufficiently late observation cannot initiate a new post. Any new, previously absent blocker must have arrived from behind. -/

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

local notation "L" => lane A axis takeAt
variable {w : Time} (run : Service A axis takeAt lo hi q)
include run

variable (launched : Launch A axis takeAt w p) (since : lo ≤ w)
include launched since

def fillTime (q : ℤ) (w H : Time) := w+(q.toNat:Time)*(2*H)
variable {m : Token}
local notation "warm" => fillTime q w A.M.P.upper

theorem blocked (bounds : p.home < i) (absent : pending A axis takeAt w u p i q)
    (early : warm ≤ u) (last : u ≤ hi) (gate : Flow q i (L u) (L t i)) :
    Turn q i (L u) (L t i) := by
  have lower := le_self_add.trans early
  have nonneg := (run.legal _ ⟨since,lower.trans last⟩ launched.tag).start
  rcases gate.causes with turn|⟨none,near,_,_,_⟩|rest
  · exact turn
  case inr.inr =>
    have pos := rest.atHead
    have none := rest.rear
    have rank : wind (i-1) p ≤ q.toNat := by unfold wind;omega
    have date : w+(wind (i-1) p:Time)*(2*A.M.P.upper) ≤ u := by
      refine le_trans ?_ early
      unfold fillTime;gcongr
    have before := extendBack run launched since absent lower last (by rw [none];simp)
    obtain ⟨b,hit,_⟩ := pressure run launched since (by omega) (by omega)
      (Missing.part before (min_le_left _ _) le_rfl) date last
    rw [none] at hit
    contradiction
  have rank : wind i p ≤ q.toNat := by unfold wind;omega
  have date : w+(wind i p:Time)*(2*A.M.P.upper) ≤ u := by
    refine le_trans ?_ early
    unfold fillTime;gcongr
  obtain ⟨b,hit,_⟩ := pressure run launched since bounds.le (by omega)
    (Missing.part absent (min_le_left _ _) le_rfl) date last
  rw [none] at hit
  contradiction

theorem blockerSource (bounds : p.home < i) (valid : 0 ≤ i ∧ i < 2*q)
    (absent : pending A axis takeAt w t p i q) (now : L t i = some m)
    (early : warm+A.M.P.upper ≤ u) (left : u ≤ t) (last : t ≤ hi)
    (other : L u i ≠ some m) :
    ∃ v, warm ≤ v ∧ v < t ∧ u < v + A.M.P.upper ∧ L v (i-1) = some m := by
  have first : lo ≤ warm := since.trans le_self_add
  obtain ⟨v,r,_,rt,paid,call,off,on⟩ := arose (run.run _ valid.1 valid.2)
    (ack:=fun z => takeAt i z = some m) (first.trans (le_self_add.trans early)) other left last now
  have start := (lt_of_add_lt_add_right (early.trans_lt paid)).le
  have read := run.step _ valid.1 valid.2 _ _ (first.trans start) (rt.trans last) call
  have endAt := call.before.le.trans rt
  have turn := blocked run launched since bounds (Missing.part absent le_rfl endAt)
    start (endAt.trans last) read
  exact ⟨v,start,call.before.trans_le rt,paid,(turn.source _ on).resolve_right
    (fun h => off h.1)⟩
end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime


