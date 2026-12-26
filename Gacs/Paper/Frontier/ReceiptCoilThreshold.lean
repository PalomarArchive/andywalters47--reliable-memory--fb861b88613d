module

public import Gacs.Paper.Frontier.ReceiptCoilFill

/-! §18.1. The same rank barrier covers waiting releases at the leading position and active sweeps. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Live.Mail Live.Mail.Drain
namespace Coil
open ClearLine Spool.Mark
set_option maxRecDepth 3200
set_option maxHeartbeats 600000
variable {s : Level} {S D : Type} {A : Scene s S D} {lo hi u v t w z : Time}
  {axis : ℤ → ℤ} {takeAt : ℤ → S → Option Token} {p b m : Token}
  {d q i y : ℤ} {book : Time → Sheet}
local notation "L" => lane A axis takeAt
local notation "H" => A.M.P.upper
local notation "base" => fee book w p
local notation "warm" => fillTime q w H
local notation "result" => hit A axis takeAt q book p w

variable (a : Pulse A axis takeAt lo hi d q book w p)
  (clear : ∀ m, p.home < m → m < q → lane A axis takeAt w m ≠ some p)
include a clear

/-- Beyond a fixed ledger threshold, every later motion is an ordinary
read of the old slots. This follows either from occupying one selected
origin or from having no sender beyond the leading position. -/
structure Threshold (A : Scene s S D) (axis : ℤ → ℤ) (takeAt : ℤ → S → Option Token)
    (lo hi : Time) (d q : ℤ) (book : Time → Sheet) (w : Time) (c : ℤ) : Prop extends
    Relay A axis takeAt lo hi d q book where
  since : lo ≤ w
  left : w ≤ hi
  startAt : d ≤ c ∧ c < q ∧ 0 ≤ d ∧ d+2 ≤ q
  noOrigin : ∀ {i u t}, (book w).rate c < (book t).rate i →
    inside d q i → fillTime q w A.M.P.upper ≤ u → t ≤ hi →
    PhysicalRead A (axis i) u t →
    lane A axis takeAt t i = coast q (lane A axis takeAt u) i

theorem Pulse.threshold : Threshold A axis takeAt lo hi d q book w p.home :=
  ⟨a.toRelay,a.since,a.left,a.startAt,fun high on early last call =>
    a.noOrigin clear high on early last call⟩

omit a clear in
theorem Relay.front (road : Relay A axis takeAt lo hi d q book)
    (after : lo ≤ w) (last : w ≤ hi) : Threshold A axis takeAt lo hi d q book w (q-1) := by
  have here := road.log.data w ⟨after,last⟩
  have start := here.chart.start
  have size := here.chart.size
  refine ⟨road,after,last,by omega,?_⟩
  intro i u t high on early final call
  have step := le_self_add.trans early
  have nonSender : q ≤ i := by
    by_contra! h
    have order := (bill here.chart here.seq on.1 (show i≤q-1 by omega) (by omega)).1
    have mono := (road.log.moves _ _ after (step.trans call.before.le) final).mono _ on
    omega
  have act := road.step i on.1 (by have := on.2;omega) u t (after.trans step) final call
  rcases act.choice with eq | offer | rest
  · exact eq
  · exact False.elim (nonSender.not_gt offer.2.1)
  have := rest.atHead;omega


end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
