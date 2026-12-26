module

public import Gacs.Paper.Frontier.ReceiptTransitScreen

/-! §18.1. If the desired post has not yet reached a suffix, that suffix is filled from the left by stamps of strictly later addresses. In particular, no new issue from empty can arise at an intervening position after this bound. -/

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
include run

variable (launched : Launch A axis takeAt w p) (since : lo ≤ w)
include launched since

def wind (i : ℤ) (p : Token) := (i-p.home).toNat

theorem pressure {i : ℤ} {t : Time}
    (near : p.home ≤ i) (within : i ≤ q+p.home)
    (unseen : Missing A axis takeAt w t p i)
    (late : w+(wind i p:Time)*(2*A.M.P.upper) ≤ t) (last : t ≤ hi) :
    ∃ a, L t i = some a ∧ p.home < a.home := by
  have lower := le_self_add.trans late
  have info := run.legal _ ⟨since,lower.trans last⟩ launched.tag
  rcases near.eq_or_lt with atHome|further
  · exact False.elim (unseen w ⟨le_rfl,lower⟩ _ atHome.ge launched.tag)
  have dec : wind (i-1) p < wind i p := by unfold wind;omega
  have paid : w+2*A.M.P.upper ≤ t := by
    have e : 1 ≤ wind i p := by unfold wind;omega
    simpa using (show w+((1:ℕ):Time)*(2*A.M.P.upper) ≤ t by
      exact le_trans (by gcongr) late)
  have rng : 0 ≤ i ∧ i < 2*q := by
    have := info.start
    have := info.stop
    omega
  obtain ⟨u,_,ut,price,gate⟩ := serviceAt run rng
    ((add_le_add_left since _).trans paid) last
  have before := speed dec late price
  have wu := le_self_add.trans before
  obtain ⟨a,tag,order⟩ : ∃ a, L u (i-1) = some a ∧ (a = p ∨ p.home < a.home) := by
    by_cases atPrev : L u (i-1) = some p
    · exact ⟨p,atPrev,.inl rfl⟩
    have still := screen run launched since (i:=i-1)
      (unseen.part (by omega) ut.le) (by omega) wu (ut.le.trans last) atPrev
    obtain ⟨b,seen,gt⟩ := pressure (by omega) (by omega) still before (ut.le.trans last)
    exact ⟨b,seen,.inr gt⟩
  have current : p.home ≤ a.home := by rcases order with rfl|later <;> omega
  obtain ⟨b,out,rank⟩ := gate.passing tag (by omega)
  refine ⟨b,out,?_⟩
  rcases rank with same|gt
  · rw [same] at out ⊢
    exact order.resolve_left (fun e => unseen _ ⟨lower,le_rfl⟩ _ le_rfl
      (out.trans (congrArg some e)))
  exact current.trans_lt gt
termination_by wind i p
end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime


