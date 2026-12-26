module

public import Gacs.Paper.Frontier.ReceiptTransitSignal

/-! §18.1. Trace a late mobile stamp back to a physical head reservation when no fresh wave is issued. A stamp at its own address must lead to the first address of that wave. -/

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
    (flame : Enabled A axis takeAt lo hi q)
include run flame

variable {t₀ : Time} (start : lo ≤ t₀)
    (full : NoStart A axis takeAt t₀ hi q)
include start full

theorem occupiedAt (valid : 0 ≤ i ∧ i < 2*q)
    (late : t₀+2*A.M.P.upper ≤ t) (last : t ≤ hi)
    (seen : L t i = some p) (mob : i < q+p.home) :
    ∃ u, t₀ ≤ u ∧ u < t ∧ t < u+2*A.M.P.upper ∧
    (Chain i (L u) p ∨ (L u i = some p ∧ (L u (i+1) ≠ some p ∨ (i = q-1 ∧ ReservedAt A axis takeAt hi q u p)))) := by
  have scene := run.run _ valid.1 valid.2
  have r : MemberRun A (axis i) t₀ hi :=
    ⟨scene.ground,(le_self_add.trans late).trans last,
      fun d h => scene.live _ ⟨start.trans h.1,h.2⟩,
      fun d h => scene.tests _ ⟨start.trans h.1,h.2⟩⟩
  obtain ⟨u,v,early,date,vt,call,out⟩ := latestCall r late last
  have h : L t i = L v i := congrArg (takeAt i) out
  exact ⟨u,early,call.before.trans_le vt,date,originOf run flame start full valid early
    (vt.trans last) call (h.symm.trans seen) mob⟩

set_option maxHeartbeats 500000 in
theorem traceBusy (late : t₀+5*A.M.P.upper ≤ t) (last : t ≤ hi)
    (seen : L t i = some p) (mobile : i < q+p.home) :
    ∃ u, t₀ ≤ u ∧ u < t ∧ t < u+5*A.M.P.upper ∧
      (Chain i (L u) p ∨ (i = q-1 ∧ ReservedAt A axis takeAt hi q u p)) := by
  have sum (w : Time) : w+5*A.M.P.upper = w+A.M.P.upper+2*A.M.P.upper+2*A.M.P.upper := by ring
  have bound : t₀+A.M.P.upper+2*A.M.P.upper+2*A.M.P.upper ≤ t := (sum t₀).symm.le.trans late
  have first : t₀+2*A.M.P.upper ≤ t := (add_le_add_left (le_self_add.trans le_self_add : t₀ ≤ t₀+A.M.P.upper+2*A.M.P.upper) (2*A.M.P.upper)).trans bound
  have info := run.legal t ⟨start.trans (le_self_add.trans late),last⟩ seen
  obtain ⟨u,low,ut,date,old⟩ := occupiedAt run flame start full info.range first last seen mobile
  have long : t < u+5*A.M.P.upper := by
    rw [sum]; exact date.trans_le (add_le_add_left (le_self_add.trans le_self_add) _)
  rcases old with prev|⟨held,above|hold⟩
  · exact ⟨u,low,ut,long,.inl prev⟩
  · by_cases next : ∃ b, L u (i+1) = some b ∧ p.home < b.home
    · exact ⟨u,low,ut,long,.inl (.inr next)⟩
    ·
      have paid := (lt_of_add_lt_add_right (bound.trans_lt date)).le
      have room := info.range
      have width := info.stop
      obtain ⟨v,_,before,cost,prior⟩ := serviceAt run (i:=i+1) (by omega)
        ((add_le_add_left (start.trans le_self_add) _).trans paid) (ut.le.trans last)
      have early := (lt_of_add_lt_add_right (paid.trans_lt cost)).le
      have gone : L v i ≠ some p := by
        intro atV
        obtain ⟨r,out,same|more⟩ :=
          prior.passing (p:=p) (by simpa only [add_sub_cancel_right] using atV) mobile
        · exact above (same ▸ out)
        exact next ⟨r,out,more⟩
      obtain ⟨d,floor,due,recent,hit⟩ :=
        changed run flame start full info.range held early before.le (ut.le.trans last) gone mobile
      refine ⟨d,floor,due.trans ut,?_,.inl hit⟩
      rw [sum]
      exact date.trans (add_lt_add_left (cost.trans (add_lt_add_left recent _)) _)

  exact ⟨u,low,ut,long,.inr hold⟩

theorem traceRespite {i : ℤ} {t : Time} {p : Token} (seen : L t i = some p) (last : t ≤ hi)
    (budget : t₀+(distance q i p:Time)*(5*A.M.P.upper) ≤ t) :
    i < q+p.home → ∃ u z, t₀ ≤ u ∧ u < t ∧ ReservedAt A axis takeAt hi q u z ∧
      (p.home = i → z.home = q-1) := by
  have info := run.legal t ⟨start.trans (le_self_add.trans budget),last⟩ seen
  intro m
  have pos : 1 ≤ distance q i p := by
    have := info.range
    have := info.stop
    unfold distance;omega
  have long : t₀+5*A.M.P.upper ≤ t := by
    simpa using (show t₀+((1:ℕ):Time)*(5*A.M.P.upper) ≤ t by
      refine le_trans ?_ budget
      gcongr)
  obtain ⟨u,l,r,price,old⟩ := traceBusy run flame start full long last seen m
  have ut := r.le.trans last
  rcases old with (prev | ⟨c,next,order⟩) | ⟨front,held⟩
  · have less : distance q (i-1) p < distance q i p := by unfold distance at *;omega
    obtain ⟨v,z,sv,vu,stay,_⟩ := traceRespite prev ut (speed less budget price) (by omega)
    have := (run.legal u ⟨start.trans l,ut⟩ prev).passed
    exact ⟨v,z,sv,vu.trans r,stay,by omega⟩
  · have less : distance q (i+1) c < distance q i p := by unfold distance at *;omega
    obtain ⟨v,z,sv,vu,stay,own⟩ := traceRespite next ut (speed less budget price) (by omega)
    have := (run.legal u ⟨start.trans l,ut⟩ next).passed
    exact ⟨v,z,sv,vu.trans r,stay,fun e => own (by omega)⟩
  exact ⟨u,p,l,r,held,by omega⟩
termination_by distance q i p


end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime


