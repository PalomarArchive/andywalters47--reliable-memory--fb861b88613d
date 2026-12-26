module

public import Gacs.Paper.Frontier.ReceiptCoilTrace

/-! §18.1. An increasing rank charge on turns rules out a residual mobile blocker after 52(Q+L) dwells. -/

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
variable {c : ℤ}
local notation "base" => Sheet.rate (book w) c
local notation "warm" => fillTime q w H

variable (a : Threshold A axis takeAt lo hi d q book w c)
include a

def weight (q i fee x : ℤ) := (i+1 + 2*(fee + 4*q - x)).toNat

theorem Threshold.rank (seen : L t i = some m) (mobile : i < q+m.home)
    (priorTag : base < (book t).rate i) (early : w ≤ t) (last : t ≤ hi) :
    1 ≤ weight q i base ((book t).rate i) ∧ weight q i base ((book t).rate i) ≤ (10*q).toNat := by
  have left := a.startAt
  have form := (a.log.data t ⟨a.since.trans early,last⟩).chart
  have origin := a.log.data w ⟨a.since,a.left⟩
  have low := (form.lower seen).trans (form.bounded seen).passed
  have high := (form.bounded seen).stop
  have on : inside d q i := ⟨low,by omega⟩
  have old := (a.log.moves w t a.since early last).mono _ on
  have cost : (book w).rate i ≤ base + 4*q := by
    rcases le_total c i with after|after
    · exact (bill origin.chart origin.seq left.1 after on.2).2
    have prior := (bill origin.chart origin.seq low after (by omega)).1
    change (book w).rate i ≤ (book w).rate c + 4*q
    omega
  unfold weight
  omega

theorem Threshold.endOfWait {i : ℤ} {t : Time} {m : Token} (seen : L t i = some m)
    (mobile : i < q+m.home) (priorTag : base < (book t).rate i) (last : t ≤ hi)
    (budget : warm+(weight q i base ((book t).rate i):Time)*(5*H) ≤ t) : False := by
  have w' : w ≤ t := le_self_add.trans (le_self_add.trans budget)
  have pos := (a.rank seen mobile priorTag w' last).1
  have late : warm+5*H ≤ t := by
    simpa using (show warm+((1:ℕ):Time)*(5*H) ≤ t by refine le_trans ?_ budget;gcongr)
  obtain ⟨u,_,ut,cost,own|more⟩ := a.traceBack seen mobile priorTag late last
  · have dec : weight q (i-1) base ((book u).rate (i-1)) <
        weight q i base ((book t).rate i) := by
      have := own.2
      unfold weight at pos ⊢;omega
    exact Threshold.endOfWait own.1 (by omega) (priorTag.trans_le own.2) (ut.le.trans last)
      (speed dec budget cost)
  obtain ⟨z,got,go,high⟩ := more
  have dec : weight q (i+1) base ((book u).rate (i+1)) <
      weight q i base ((book t).rate i) := by unfold weight at pos ⊢;omega
  exact Threshold.endOfWait got go (priorTag.trans high) (ut.le.trans last) (speed dec budget cost)
termination_by weight q i ((book w).rate c) ((book t).rate i)
decreasing_by all_goals assumption

def readyAt (q : ℤ) (w h : Time) := w+52*(q.toNat:Time)*h

theorem Threshold.cleared (late : readyAt q w H ≤ t) (last : t ≤ hi)
    (seen : L t i = some m) (mobile : i < q+m.home) : (book t).rate i ≤ base := by
  by_contra! prior
  have range := a.startAt
  have full : w ≤ t := le_self_add.trans late
  have lim := (a.rank seen mobile prior full last).2
  refine a.endOfWait seen mobile prior last (le_trans ?_ late)
  have equation : readyAt q w H = warm+((10*q).toNat:Time)*(5*H) := by
    unfold readyAt fillTime
    rw [show (10*q).toNat = 10*q.toNat by omega,Nat.cast_mul,Nat.cast_ofNat]
    ring
  rw [equation]
  gcongr


end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime



