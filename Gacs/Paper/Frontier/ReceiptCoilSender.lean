module

public import Gacs.Paper.Frontier.ReceiptCoilPostingPin

/-! §18.4. Physical sender interface. Quick controls consecutive changes only. The outstanding permission is derived on all actual calls with the earlier chart. -/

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

structure Sender (A : Scene s S D) (axis : ℤ → ℤ) (takeAt : ℤ → S → Option Token)
    (lo hi : Time) (d q : ℤ) (book : Time → Sheet) : Prop extends
    Relay A axis takeAt lo hi d q book where
  ratio : 2*A.M.P.upper ≤ 3*A.M.P.lower
  quick : ∀ i, d ≤ i → i<q → Quick A (axis i) lo hi
  light : ∀ i, d ≤ i → i<q → ∀ u v, lo ≤ u → v ≤ hi →
    PhysicalRead A (axis i) u v →
    lane A axis takeAt u i = none → lamp q i (lane A axis takeAt u) →
    ∃ p, lane A axis takeAt v i = some p ∧ p.home = i
  pending : ∀ u, lo ≤ u → u ≤ hi → ∃ m, Chart d q (lane A axis takeAt u) m ∧
    ∀ i, inside d q i → ∀ z v, lo ≤ z → z ≤ u → u < v → v ≤ hi →
      PhysicalRead A (axis i) z v →
      Writes d q i m (update d q i (m i) (lane A axis takeAt v i))

variable (a : Sender A axis takeAt lo hi d q book)
include a

theorem Sender.span (first : lo ≤ hi) : 0 ≤ d ∧ d+2 ≤ q :=
  let state := (a.log.data _ ⟨first,le_rfl⟩).chart
  ⟨state.start,state.size⟩

theorem Sender.put (on : d ≤ i) (near : i<q) (low : lo ≤ u) (last : t ≤ hi)
    (call : PhysicalRead A (axis i) u t) (out : L t i = some p) (old : L u i ≠ some p)
    (home : p.home=i) : L u i = none ∧ lamp q i (L u) := by
  have now := (a.log.data u ⟨low,call.before.le.trans last⟩).chart
  have high := now.size
  have start := now.start
  have act := a.step i on (by omega) _ _ low last call
  rcases act.choice with move|post|pause
  · have done := move.symm.trans out
    rw [coast] at done
    cases seen : L u i <;> rw [seen] at done <;> dsimp only at done <;> split at done
    · have := (now.bounded done).passed
      omega
    · contradiction
    · have := (now.bounded done).passed
      omega
    exact False.elim (old (seen.trans done))
  · exact ⟨post.1,act.lampOn post⟩
  exact False.elim (old (pause.stays.symm.trans out))

theorem Sender.born (on : d ≤ i) (near : i<q) (low : lo+H ≤ z) (past : z ≤ t) (last : t ≤ hi)
    (out : L t i = some p) (old : L z i ≠ some p)
    (home : p.home=i) :
    ∃ u v, lo ≤ u ∧ z < u+H ∧ v ∈ Set.Ioc z t ∧ Birth A axis takeAt i p u v := by
  have start := le_self_add.trans low
  have range := a.span (start.trans (past.trans last))
  obtain ⟨u,v,zv,vt,paid,call,off,put,actual,_⟩ :=
    broke (a.run i on (by omega)) (ack:=fun x => takeAt i x = some p) start old past last out
  have early := (lt_of_add_lt_add_right (low.trans_lt paid)).le
  exact ⟨u,v,early,paid,⟨zv,vt⟩,home,call,actual,
    (a.put on near early (vt.trans last) call put off home).1,put⟩


end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
