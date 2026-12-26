module

public import Gacs.Paper.Frontier.ReceiptCoilSweep

/-! §18.4. At a physical rear post, the bearer has no twin farther along the sender. Older deliveries can still be circulating on the arm and receiving bank. -/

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

variable {x : Lane} {m₀ : ℤ → Mark}

theorem Chart.emptyPrefix (h : Chart d q x m₀) {i y : ℤ} (floor : d ≤ i)
    (before : i ≤ y) (near : y < q) (free : m₀ y = hollow y) : x i=none := by
  have pos := h.start
  rcases before.eq_or_lt with same|less
  · subst y
    rw [←h.exactAt i ⟨floor,by omega⟩,free]
    rfl
  exact Chart.emptyPrefix h floor (y:=y-1) (by omega) (by omega)
    (h.clearRear (by omega) (by omega) (by rwa [sub_add_cancel]))
termination_by (y-i).toNat
decreasing_by omega

theorem Chart.tailStep (h : Chart d q x m₀) (low : d ≤ i) (far : i+1 < q)
    (tail : x (i+1) = some p) (own : p.home=d) :
    x i = some p ∨ m₀ i=hollow i := by
  have beginAt := h.start
  have on : inside d q i := ⟨low,by omega⟩
  have rel := h.front on (by omega)
  have valid := h.valid on
  rw [h.letter ⟨by omega,by omega⟩ tail] at rel
  cases k : m₀ i with
  | hollow n =>
    rw [k] at rel valid
    simp only [fits] at rel
    have floor : d ≤ n := valid.1
    right
    rw [show n=i by omega]
  | ink z =>
    rw [k] at rel valid
    have floor := valid.1
    have pulse : z=p := by rcases rel with rfl|e|⟨_,_,_⟩ <;> first | rfl | omega
    left
    rw [←h.exactAt _ on,k,pulse]
    rfl

theorem Chart.toward (h : Chart d q x m₀) {i y : ℤ} (on : d ≤ i)
    (last : i ≤ y) (near : y<q) (tail : x y = some p) (own : p.home=d) :
    x i = some p ∨ x i = none := by
  rcases last.eq_or_lt with rfl|e
  · exact .inl tail
  rcases h.tailStep (i:=y-1) (by omega) (by omega) (by rwa [sub_add_cancel]) own with prev|pre
  · exact Chart.toward h on (by omega) (by omega) prev own
  exact .inr (h.emptyPrefix on (by omega) (by omega) pre)
termination_by (y-i).toNat
decreasing_by omega

theorem Chart.forwardTail (h : Chart d q x m₀) {i y : ℤ} (on : d ≤ i)
    (last : i < y) (near : y<q) (tail : x y = some p) (own : p.home=d)
    (seen : x i = some p) : x (i+1) = some p := by
  rcases (show i+1 ≤ y by omega).eq_or_lt with e|e
  · rwa [e]
  rcases h.tailStep (i:=y-1) (by omega) (by omega) (by rwa [sub_add_cancel]) own with prev|pre
  · exact Chart.forwardTail h on (by omega) (by omega) prev own seen
  have empty := h.emptyPrefix on (by omega) (by omega) pre
  rw [empty] at seen
  contradiction
termination_by (y-i).toNat
decreasing_by omega

theorem Sender.pulseTail (a : Sender A axis takeAt lo hi d q book)
    (first : lo+H ≤ u) (post : Birth A axis takeAt d p u w) (last : w ≤ hi) :
    Pulse A axis takeAt lo hi d q book w p ∧
      ∀ i, p.home < i → i < q → L w i ≠ some p := by
  have start := (le_self_add.trans first).trans post.began.before.le
  have current := (a.log.data w ⟨start,last⟩).chart
  have dim := current.size
  refine ⟨⟨a.toRelay,start,last,?_,?_⟩,?_⟩
  · rw [post.home];exact post.step
  · rw [post.home];exact post.mark
  intro i high below seen
  have go := current.forwardTail le_rfl (post.home ▸ high : d < i) below seen post.home post.mark
  exact a.noAck le_rfl (by omega) first post last le_rfl last le_self_add go


end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

