module

public import Gacs.Paper.Frontier.ReceiptCoilClear

/-! §18.1. Within two additional upper dwells per hop the selected copy reaches its true terminal slot. -/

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

theorem Pulse.byDate {i : ℤ} {t : Time} (extra : ∀ m, p.home < m → m ≤ i → L w m ≠ some p)
    (near : p.home ≤ i) (far : i ≤ q+p.home)
    (budget : readyAt q w H + (wind i p:Time)*(2*H) ≤ t) (last : t ≤ hi) : result t i := by
  have start := a.startAt
  have early : w ≤ readyAt q w H := le_self_add
  have wt := early.trans (le_self_add.trans budget)
  rcases near.eq_or_lt with home|later
  · subst i;exact a.home wt
  have paid : lo + 2*H ≤ t := by
    have plenty : 1 ≤ wind i p := by unfold wind;omega
    have := a.since.trans early
    simpa using (show lo+((1:ℕ):Time)*(2*H) ≤ t by refine le_trans ?_ budget; gcongr)
  obtain ⟨u,v,old,date,vt,call,sw,_⟩ := a.toRelay.recent (i:=i) (by omega) (by omega) paid last
  have dec : wind (i-1) p < wind i p := by unfold wind;omega
  have before := speed dec budget date
  have after := le_self_add.trans before
  have ut := call.before.le.trans vt
  have prior := Pulse.byDate (i:=i-1) (fun m h z => extra _ h (by omega)) (by omega) (by omega) before (ut.trans last)
  by_cases won : result u i
  · exact won.extend ut
  obtain ⟨input,weight⟩ := a.held (fun e => extra _ e (by omega)) prior (by omega) (by rwa [sub_add_cancel]) (ut.trans last)
  have eq : i-1+1=i := by omega
  have got := a.toRelay.offer (i:=i-1) old (vt.trans last) (by rwa [eq]) input (by omega)
  rw [eq] at got
  rcases got with seen|⟨m,front,go,high⟩
  · refine ⟨v,⟨(early.trans after).trans call.before.le,vt⟩,sw,seen,fun within => ?_⟩
    have exactCopy := a.toRelay.copy (i:=i-1)
      (by rw [eq]; exact ⟨by omega,within⟩) old (vt.trans last)
      (by rwa [eq]) input (by rwa [eq])
    rw [eq] at exactCopy
    exact exactCopy.trans weight
  rw [weight] at high
  exact False.elim (high.not_ge ((a.threshold clear).cleared after (ut.trans last) front go))
termination_by wind i p

omit clear in
theorem Pulse.arrival (all : ∀ m, p.home < m → L w m ≠ some p) (room : w+62*(q.toNat:Time)*H ≤ hi) :
    ∃ v ∈ Set.Icc w (w+62*(q.toNat:Time)*H), L v (q+p.home) = some p := by
  have start := a.startAt
  have pay : readyAt q w H + (wind (q+p.home) p:Time)*(2*H) ≤ w+62*(q.toNat:Time)*H := by
    rw [show wind (q+p.home) p=q.toNat by unfold wind;omega]
    unfold readyAt
    calc
      _ = w+54*(q.toNat:Time)*H := by ring
      _ ≤ _ := by gcongr;norm_num
  obtain ⟨v,h,_,seen,_⟩ := a.byDate (fun _ h _ => all _ h) (fun _ h _ => all _ h) (by omega) le_rfl pay room
  exact ⟨v,h,seen⟩


end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime


