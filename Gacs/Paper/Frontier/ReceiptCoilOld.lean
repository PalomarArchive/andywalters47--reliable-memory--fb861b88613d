module

public import Gacs.Paper.Frontier.ReceiptCoilSourcePin

/-! §18. A vacant head separates every old mobile stamp at a strictly greater rank. The arm may still be full. -/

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
variable {c : Sheet} {x : Lane}

theorem Ready.beyond (a : Ready d q x c) (free : x (q-1) = none)
    {i : ℤ} {p : Token} (on : inside d q i) (present : x i = some p) :
    c.rate (q-1) < c.rate i := by
  have width := a.chart.size
  have low := on.1
  have pos := a.chart.start
  have far := on.2
  have front : q ≤ i := by
    by_contra! e
    rw [a.chart.clean low e free] at present
    contradiction
  have prior : inside d q (i-1) := ⟨by omega,by omega⟩
  have step := a.seq (i-1) prior.1 (by omega)
  rw [sub_add_cancel,a.chart.letter on present] at step
  cases rear : x (i-1) with
  | some b =>
    have rise := Ready.beyond a free prior rear
    exact rise.trans_le (bill a.chart a.seq prior.1 (by omega) far).1
  | none =>
    have order := (bill a.chart a.seq (i:=i-1) (by omega : d ≤ q-1) (by omega) (by omega)).1
    obtain ⟨h,blank⟩ := a.chart.empty prior rear
    have edge := a.chart.valid prior
    rw [blank] at step edge
    have label := edge.2.2.2 (by omega)
    have stop := (a.chart.bounded present).stop
    have beginAt := a.chart.lower present
    simp only [gap] at step
    split at step <;> omega
termination_by (i-d).toNat
decreasing_by omega

theorem Relay.reused (a : Relay A axis takeAt lo hi d q book)
    (first : lo ≤ u) (last : t ≤ hi) (on : inside d q i)
    (call : PhysicalRead A (axis i) u t)
    (before : L u i = some p) (after : L t i = some p) :
    (book u).rate i = (book t).rate i := by
  rw [a.debit on first last call,
      (a.log.data _ ⟨first,call.before.le.trans last⟩).chart.letter on before,
      (a.log.data _ ⟨first.trans call.before.le,last⟩).chart.letter on after,gap_self,sub_zero]

theorem Relay.prevDebit (a : Relay A axis takeAt lo hi d q book)
    (first : lo ≤ u) (last : t ≤ hi) (on : inside d q i)
    (call : PhysicalRead A (axis i) u t)
    (after : L t i = some p) (stepped : p.home < i) :
    (book u).rate (i-1) ≤ (book t).rate i := by
  have width := on.2
  have low := (a.log.data t ⟨first.trans call.before.le,last⟩).chart.lower after
  by_cases same : L u i = some p
  · have old := a.log.data u ⟨first,call.before.le.trans last⟩
    rw [←a.reused first last on call same after]
    exact (bill old.chart old.seq (by omega) (by omega) width).1
  have act := a.step _ on.1 (by omega) _ _ first last call
  have old : L u (i-1)=some p := by
    rcases act.choice with coasted|⟨_,_,b,out,own⟩|stay
    · rw [coasted,coast] at after
      cases v : L u i <;> rw [v] at after <;> dsimp only at after <;> split at after
      · exact after
      · contradiction
      · exact after
      exact False.elim (same (v.trans after))
    · cases Option.some.inj (out.symm.trans after);omega
    exact False.elim (same (stay.stays.symm.trans after))
  have h := a.copy (i:=i-1) (by rwa [sub_add_cancel]) first last
    (by rwa [sub_add_cancel]) old (by rwa [sub_add_cancel])
  rw [sub_add_cancel] at h
  exact h.symm.le


end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
