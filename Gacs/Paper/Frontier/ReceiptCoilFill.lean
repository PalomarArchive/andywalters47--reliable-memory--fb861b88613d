module

public import Gacs.Paper.Frontier.ReceiptCoilWait

/-! §18.1. The attempted leading reserve cannot impede an outstanding launch after the actual sender has been fully served. -/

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

omit a clear in
theorem Choice.filled {x : Lane} {output : Option Token} (gate : Choice d q i x output)
    (front : i < q) (source : x (i-1) = some b) (zero : 0 ≤ b.home) : output ≠ none := by
  have ready : Drain.ready q i x := by
    intro z hit
    cases Option.some.inj (source.symm.trans hit)
    omega
  rcases gate.choice with rfl |⟨_,_,_,rfl,_⟩|rest
  · rw [coast]
    cases x i <;> dsimp only <;> simp only [ready,true_and,ite_true] <;>
      first | solve | simp [source] | split <;> simp [source]
  · simp
  rw [rest.stays]; exact rest.old

theorem Pulse.rear (front : i < q) (absent : ¬result t i)
    (last : t ≤ hi)
    (busy : ¬ result t (i-1) → L t (i-1) ≠ none) : L t (i-1) ≠ none := by
  by_cases done : result t (i-1)
  · have pos := a.startAt
    obtain ⟨seen,_⟩ := a.held (fun e => clear _ e (by omega)) done (by omega)
      (by rwa [sub_add_cancel]) last
    rw [seen];simp
  exact busy done

theorem Pulse.press {i : ℤ} {t : Time} (near : p.home ≤ i) (front : i < q) (absent : ¬result t i)
    (late : w+(wind i p:Time)*(2*H) ≤ t) (last : t ≤ hi) : L t i ≠ none := by
  have low := le_self_add.trans late
  have first := a.startAt
  rcases near.eq_or_lt with rfl|before
  · exact False.elim (absent (a.home low))
  have dec : wind (i-1) p < wind i p := by unfold wind;omega
  have paid : lo+2*H ≤ t := by
    have positive : 1 ≤ wind i p := by unfold wind;omega
    have := a.since
    simpa using (show lo+((1:ℕ):Time)*(2*H) ≤ t by refine le_trans ?_ late;gcongr)
  obtain ⟨u,v,early,date,vt,call,_,out⟩ := a.toRelay.recent (i:=i) (by omega) (by omega) paid last
  have due := speed dec late date
  have ut := call.before.le.trans vt
  have gt := vt.trans last
  have missed : ¬result u i := fun h => absent (h.extend ut)
  have active := a.rear clear front missed (ut.trans last)
    (fun no => Pulse.press (i:=i-1) (by omega) (by omega) no due (ut.trans last))
  obtain ⟨b,seen⟩ := Option.ne_none_iff_exists'.mp active
  have nonneg := ((a.log.data u ⟨early,ut.trans last⟩).chart.bounded seen).start
  rw [out]
  exact (a.step i (by omega) (by omega) u v early gt call).filled front seen nonneg
termination_by wind i p

theorem Pulse.noOrigin (earlier : base < (book t).rate i)
    (on : inside d q i) (start : warm ≤ u) (last : t ≤ hi)
    (call : PhysicalRead A (axis i) u t) :
    L t i = coast q (L u) i := by
  have wu : w ≤ u := le_self_add.trans start
  have more := a.startAt
  have high := call.before.le.trans last
  have inTime : (book t).rate i ≤ (book w).rate i :=
    (a.log.moves w t a.since (wu.trans call.before.le) last).mono i on
  have front : p.home < i := by
    by_contra! under
    have c := a.log.data w ⟨a.since,a.left⟩
    have e := (bill c.chart c.seq on.1 under (by omega)).1
    unfold fee at earlier
    omega
  have absent : ¬ result u i := by
    rintro ⟨z,⟨l,r⟩,_,_,mark⟩
    have e := (a.log.moves z t (a.since.trans l) (r.trans call.before.le) last).mono _ on
    exact earlier.not_ge (e.trans_eq (mark on.2))
  have left (n : ℤ) (top : n ≤ q) : w+(wind n p:Time)*(2*H) ≤ u := by
    have small : wind n p ≤ q.toNat := by unfold wind;omega
    refine le_trans ?_ start
    unfold fillTime
    gcongr
  have move := a.step _ on.1 (by have := on.2;omega) _ _ (a.since.trans wu) last call
  rcases move.choice with yes | ⟨bad,short,_⟩ | stop
  · exact yes
  · exact False.elim (a.press clear front.le short absent (left i short.le) high bad)
  have lim := stop.atHead
  have y := left (i-1) (by omega)
  exact False.elim (a.rear clear (by omega) absent high
    (fun no => a.press clear (by omega) (by omega) no y high) stop.rear)


end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime



