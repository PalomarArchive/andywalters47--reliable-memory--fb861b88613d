module

public import Cont.Opening
public import Cont.Persist
public import Cont.Retired5
public import Cont.Marked2

/-! **The outcome of a settled low row.** In a clean band its stretch ends no later than `ripeN` dates after the start. There all its cells
have the order to retire, and then the body is bare or a new conversion has taken place; or the decoder captures the row with a present
word soon after. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open Gacs.Paper.Frontier.Stage.Pending Gacs.Paper.Frontier.Stage.Ballot Gacs.Paper.Frontier.WorkBand Gacs.Paper.Frontier.WorkBand.Cycle
open scoped Classical ENNReal
noncomputable section

variable (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} {z : ℤ} {a N m : ℕ}

theorem low_outcome (C : Clean j z a N) (A : armSites j z a N) (m3 : highN j.s ≤ m)
    (low : Nineteen.settled j.r j.h z (date a (m+2*highN j.s)))
    (clear : j.clearBand z (leadIn j.s (date a (m+2*highN j.s))) (splitEnd j.s (date a N))) (long : m+ripeN j ≤ N) :
    ∃ i ≤ N, date a (m+2*highN j.s)+j.s.next.low ≤ date a i ∧ Stretch j z (date a m) (date a i) (j.s.Q/2) ∧
      date a m+(lead j.s:Time)*j.s.high ≤ date a i ∧
      (Doom.agreed j z (date a i) ∨ ∃ v, date a i < v ∧ v ≤ splitEnd j.s (date a i) ∧ captures j.r j.h z v ∧
        j.U.L.present (fromRow j.r j.h z v)) := by
  have room := Assembly.receiver.room g
  have H1 : 0 < j.s.high := by rw [← high_cast]; exact_mod_cast highN_pos j
  have start : 3*j.s.high ≤ date a (m+2*highN j.s) := by
    rw [← high_cast]
    unfold date
    exact_mod_cast (by omega : 3*highN j.s ≤ a+(m+2*highN j.s))
  have e : seedAt j.s (date a (m+2*highN j.s)) = date a m := by
    have := seed_date start
    have e2 : date a (m+2*highN j.s) = date a m+2*j.s.high := by rw [date_add]; push_cast; rw [high_cast]
    rw [e2] at this ⊢
    exact add_right_cancel this
  have clear' := clearBand_mono clear le_rfl (FinishSpan.end_later j.s (date a N))
  have ripe := ripens_low C A start low e clear' long
  obtain ⟨hi,s,_,paid,hit,up⟩ := stretch_clear (j := j) room start low clear' ripe
  rw [e] at s paid
  obtain ⟨n,hn⟩ := stretch_date s
  have after : date a m ≤ hi := le_self_add.trans paid
  obtain ⟨i,rfl⟩ : ∃ i, n = a+i := by
    refine ⟨n-a,?_⟩
    have : a+m ≤ n := by rw [hn] at after; unfold date at after; exact_mod_cast after
    omega
  obtain rfl : hi = date a i := hn
  have iN : i ≤ N := date_le.mp hit
  refine ⟨i,iN,up,s,paid,?_⟩
  rcases retire_or_keep j s with gone|kept
  · exact .inl gone
  have band : j.clearBand z (date a m) (splitEnd j.s (date a i)) :=
    clearBand_mono clear (by rw [← e]; exact le_self_add) (splitEnd_mono j.s hit)
  obtain ⟨v,v1,v2,cap⟩ := postCut s room paid band kept
  have band' : j.clearBand z (date a m) v := clearBand_mono band le_rfl v2
  have clip : Caller.Clip j z (date a m) (date a i) v (j.s.Q/2) :=
    ⟨room,s.strip,paid,s.late,kept,v1.le,.inl v2,j.outer_rim band',untilEnd s band'⟩
  exact .inr ⟨v,v1,v2,cap,speaks j s clip cap⟩

/-- The dates from the start of a settled low row to the end of its retirement. -/
def leaveN {p : Design} {d : ℝ} (j : Stage p d) : ℕ := highN j.s+(2817*highN j.s+spentN j+stripN j 0)

end
end Gacs.Paper.SteadyBirth
