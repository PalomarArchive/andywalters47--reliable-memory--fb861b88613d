module

public import Gacs.Paper.Frontier.ReceiptLeaseOpen

/-! §18.4. Losing one's own address is cheaper than obtaining a wholly blank slot. Only use the latter for the arbitrary-date warmup. -/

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
local notation "H" => A.M.P.upper
variable {w d : Time} (run : Service A axis takeAt lo hi q)
    (flame : Enabled A axis takeAt lo hi q)
    (cost : Charges A axis takeAt lo hi q)
    (size : 2 ≤ q) (start : lo ≤ w)
    (no : NoStart A axis takeAt w hi q)

theorem Flow.ordinary {x : Lane} {y : Option Token} (gate : Flow q i x y)
    (on : i ≠ q-1) : Turn q i x y ∨ Posting q i x y :=
  gate.causes.imp_right (fun h => h.resolve_right fun held => on held.atHead)

include run

theorem unmarked (flame : Enabled A axis takeAt lo hi q) (size : 2 ≤ q)
    (bounds : 0 ≤ i ∧ i < q) (after : lo ≤ w)
    (room : w+20*(q.toNat:Time)*A.M.P.upper ≤ hi) :
    ∃ t ∈ Set.Icc w (w+20*(q.toNat:Time)*A.M.P.upper), ∀ p, L t i = some p → p.home ≠ i := by
  let due := w+20*(q.toNat:Time)*A.M.P.upper
  let first := fillTime q w A.M.P.upper
  have wr : w ≤ due := le_self_add
  have sub := Service.cut run after room wr
  have sub' := Enabled.cut flame after room
  have equation : due = first+18*(q.toNat:Time)*A.M.P.upper := by
    unfold due first fillTime
    ring
  by_contra! own
  have always (d : Time) (hd : d ∈ Set.Icc w due) : L d i ≠ none := by
    obtain ⟨p,tag,_⟩ := own _ hd
    rw [tag]
    simp
  have occupied : ∀ d ∈ Set.Icc first due, L d (q-1) ≠ none := by
    intro d h
    have budget := h.1
    unfold first fillTime at budget
    exact crowd sub (by omega) always (le_trans (by gcongr;omega) budget) h.2
  have no : NoStart A axis takeAt first due q := by
    intro u t left right call off
    exact False.elim (occupied u ⟨left,call.before.le.trans right⟩ off)
  obtain ⟨p,h,self⟩ := own due ⟨wr,le_rfl⟩
  exact localGone sub sub' size (show w ≤ first from le_self_add) no bounds
    equation.ge le_rfl h self

theorem relieved (flame : Enabled A axis takeAt lo hi q)
    (cost : Charges A axis takeAt lo hi q) (size : 2 ≤ q)
    (bounds : 0 ≤ i ∧ i < q) (after : lo ≤ w)
    (room : w+2532*(q.toNat:Time)*A.M.P.upper ≤ hi) :
    ∃ t ∈ Set.Icc w (w+2532*(q.toNat:Time)*A.M.P.upper), L t i = none := by
  let due := w+2532*(q.toNat:Time)*A.M.P.upper
  let first := fillTime q w A.M.P.upper
  have wr : w ≤ due := le_self_add
  have sub := Service.cut run after room wr
  have sub' := Enabled.cut flame after room
  have equation : due = first+2530*(q.toNat:Time)*A.M.P.upper := by
    unfold due first fillTime
    ring
  by_contra! always
  have occupied : ∀ d ∈ Set.Icc first due, L d (q-1) ≠ none := by
    intro d h
    have budget := h.1
    unfold first fillTime at budget
    exact crowd sub (by omega) always (le_trans (by gcongr;omega) budget) h.2
  have no : NoStart A axis takeAt first due q := by
    intro u t left right call off
    exact False.elim (occupied u ⟨left,call.before.le.trans right⟩ off)
  exact mustOpen sub sub' (cost.cut after room) size (show w ≤ first from le_self_add)
    no equation.ge

end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime


