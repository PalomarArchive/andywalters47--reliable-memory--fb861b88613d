module

public import Gacs.Paper.Frontier.ReceiptTransitHold

/-! §18.1. At any earlier date, a still unvisited suffix extends by one if the pitch behind that suffix bears a different stamp. The conclusion stops at the intended terminal pitch. -/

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

theorem screen (unseen : Missing A axis takeAt w t p (i+1))
    (moving : i < q+p.home) (later : w ≤ t) (last : t ≤ hi) (neq : L t i ≠ some p) :
    Missing A axis takeAt w t p i := by
  intro d date m lower found
  rcases lower.eq_or_lt with rfl|strict
  · have info := run.legal d ⟨since.trans date.1,date.2.trans last⟩ found
    obtain ⟨u,when',sw,tag⟩ : ∃ u ∈ Set.Icc w t, switch A.h (axis i) u ∧ L u i = some p := by
      by_cases atW : L w i = some p
      · have eq : p.home = i := info.passed.eq_or_lt.resolve_right (fun lt => launched.clear _ lt atW)
        exact ⟨w,⟨le_rfl,later⟩,eq ▸ launched.committed,atW⟩
      obtain ⟨v,vw,vd,action,notOld,_⟩ := firstExit
        (run.run _ info.range.1 info.range.2).ground.regular.right
        (run.run _ info.range.1 info.range.2).ground.regular.finite
        (x:=axis i) (P:=fun y => takeAt i y ≠ some p)
        date.1 atW (not_not.mpr found)
      exact ⟨v,⟨vw.le,vd.trans date.2⟩,action,not_not.mp notOld⟩
    have missing : Missing A axis takeAt u t p (i+1) :=
      fun r h n l => unseen _ ⟨when'.1.trans h.1,h.2⟩ n l
    exact neq (holds run sw tag missing moving (since.trans when'.1) when'.2 last)
  exact unseen _ date _ (by omega) found

def pending (A : Scene s S D) (axis : ℤ → ℤ) (takeAt : ℤ → S → Option Token)
    (w t : Time) (p : Token) (i q : ℤ) :=
  Missing A axis takeAt w t p (min i (q+p.home))

theorem extendBack (unseen : pending A axis takeAt w t p i q)
    (later : w ≤ t) (last : t ≤ hi)
    (neq : L t (i-1) ≠ some p) :
    pending A axis takeAt w t p (i-1) q := by
  unfold pending at *
  by_cases early : i ≤ q+p.home
  · rw [min_eq_left early] at unseen
    rw [min_eq_left (by omega)]
    exact screen run launched since (unseen.part (by omega) le_rfl) (by omega) later last neq
  exact unseen.part (by omega) le_rfl
end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

