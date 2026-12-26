module

public import Gacs.Paper.Frontier.ReceiptReverseTrigger

/-! §18.1. The entire sending side is exposed in two upper dwells per pitch given one leading two-dwell signal. No assumptions on prior waves or the leg that is already in flight. -/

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

variable (ratio : 2*A.M.P.upper ≤ 3*A.M.P.lower)
    (prompt : ∀ i, 0 ≤ i → i < q → Quick A (axis i) lo hi)
include ratio prompt

theorem backward {b : Time} (inside : 0 ≤ i ∧ i+1 < q)
    (first : lo+A.M.P.upper ≤ b) (lit : Signal A axis takeAt hi (i+1) b)
    (budget : b+2*A.M.P.upper ≤ hi) :
    ∃ t ∈ Set.Ioc b (b+2*A.M.P.upper), Signal A axis takeAt hi i t := by
  have r := run.run i inside.1 (by omega)
  rw [two_mul,←add_assoc] at budget ⊢
  have low := le_self_add.trans first
  obtain ⟨d,start,limit⟩ := nextWithin r low (le_self_add.trans budget)
  have endAt := add_le_add_left limit A.M.P.upper
  obtain ⟨t,next,paid⟩ := nextWithin r (low.trans start.1.le) (endAt.trans budget)
  rcases prompted run inside first lit ratio (prompt i inside.1 (by omega))
    start limit next (paid.trans (endAt.trans budget)) flame (le_self_add.trans budget) with e|e
  · exact ⟨d,⟨start.1,limit.trans le_self_add⟩,e⟩
  exact ⟨t,⟨start.1.trans next.1,paid.trans endAt⟩,e⟩

theorem reaches {m : ℤ} {b : Time} (inside : 0 ≤ i ∧ i ≤ m ∧ m < q)
    (first : lo+A.M.P.upper ≤ b) (lit : Signal A axis takeAt hi m b)
    (budget : b+((m-i).toNat:Time)*(2*A.M.P.upper) ≤ hi) :
    ∃ t ∈ Set.Icc b (b+((m-i).toNat:Time)*(2*A.M.P.upper)), Signal A axis takeAt hi i t := by
  rcases inside.2.1.eq_or_lt with rfl|on
  · exact ⟨b,⟨le_rfl,le_self_add⟩,lit⟩
  have split : b+((m-i).toNat:Time)*(2*A.M.P.upper) =
      b+2*A.M.P.upper+((m-1-i).toNat:Time)*(2*A.M.P.upper) := by
    rw [show (m-i).toNat = (m-1-i).toNat+1 by omega,Nat.cast_add,Nat.cast_one];ring
  rw [split] at budget ⊢
  obtain ⟨d,start,exposed⟩ := backward run flame ratio prompt (i:=m-1) (by omega) first
    (by simpa using lit) (le_self_add.trans budget)
  obtain ⟨t,h,row⟩ := reaches (by omega) (first.trans start.1.le) exposed
    ((add_le_add_left start.2 _).trans budget)
  exact ⟨t,⟨start.1.le.trans h.1,h.2.trans (add_le_add_left start.2 _)⟩,row⟩
termination_by (m-i).toNat
decreasing_by omega

theorem sweepBack {b : Time} (first : lo+A.M.P.upper ≤ b)
    (lit : Signal A axis takeAt hi (q-1) b) (budget : fillTime q b A.M.P.upper ≤ hi)
    (inside : 0 ≤ i ∧ i < q) :
    ∃ t ∈ Set.Icc b (fillTime q b A.M.P.upper), Signal A axis takeAt hi i t := by
  have bound : b+((q-1-i).toNat:Time)*(2*A.M.P.upper) ≤ fillTime q b A.M.P.upper := by
    unfold fillTime
    gcongr;omega
  obtain ⟨t,h,r⟩ := reaches run flame ratio prompt (by omega) first lit (bound.trans budget)
  exact ⟨t,⟨h.1,h.2.trans bound⟩,r⟩

end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

