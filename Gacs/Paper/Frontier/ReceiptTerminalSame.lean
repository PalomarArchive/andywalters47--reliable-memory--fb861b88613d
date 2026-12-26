module

public import Gacs.Paper.Frontier.ReceiptTerminalPin

/-! §18.1. Preserve all nonterminal comparisons, literal replay and already ordered traffic. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live
namespace Landing

private theorem marked {x : Face} {v : Live.Letter} (ok : atReceipt x v = true) :
    ∃ z, v = some z ∧ x.addr = z.target := by
  cases v with
  | none => contradiction
  | some z => exact ⟨z,rfl,by simpa [atReceipt] using ok⟩

theorem sameOrder : Preserved := by
  intro s mode i k l f
  dsimp only
  intro fwd rev pass
  have ahead : (ordered k (i.center.mail k l f) (forward s i k l f) ||
      nextReceipt s mode i k l f) = ordered k (i.center.mail k l f) (forward s i k l f) := by
    cases e : nextReceipt s mode i k l f with
    | false => simp
    | true =>
      simp only [nextReceipt,Bool.and_eq_true,Bool.or_eq_true] at e
      rcases pass with rfl|⟨h,_⟩
      · exact (Bool.false_ne_true e.1.1).elim
      rcases h with h|h|h
      · simp [h]
      · have eq : ∀ z : Edge, (match z with | .touching | .extended => true | _ => false) = true →
            z = .touching ∨ z = .extended := by
          intro z;cases z <;> simp
        exact (h (e.1.2.imp_right (eq _))).elim
      exact (h (marked e.2)).elim
  have back : (ordered (!k) (i.center.mail k l f) (incoming s i k l f).letter ||
      oldReceipt mode i k l f) = ordered (!k) (i.center.mail k l f) (incoming s i k l f).letter := by
    cases e : oldReceipt mode i k l f with
    | false => simp
    | true =>
      simp only [oldReceipt,Bool.and_eq_true] at e
      rcases pass with rfl|⟨_,h⟩
      · exact (Bool.false_ne_true e.1.1).elim
      rcases h with h|h|h
      · simp [h]
      · exact (Bool.false_ne_true (h.symm.trans e.1.2)).elim
      exact (h (marked e.2)).elim
  simp only [Live.move,previous,ahead,back,fwd,rev,Bool.or_false]
  cases i.center.mail k l f <;> cases (incoming s i k l f).letter <;> rfl

end Landing

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime



