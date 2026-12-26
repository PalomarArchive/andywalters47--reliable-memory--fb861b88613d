module

public import Gacs.Paper.Frontier.ReceiptDrainFront

/-! §18.1. The stamp data always come from one old site, an actual local issue, or the rear neighbor after its crossing edit. This holds also when order checks fail or posting is enabled. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Stage Stage.Ballot
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
  {δ : ℝ} (j : Stage a.design δ) {x y : ℤ} {w u v t lo hi : Time} {k l : Bool} {f : Live.Field}

open Live.Mail Live.Mail.Drain
namespace ClearLine
variable {fromRow intoRow : ℕ → ℤ} {i : ℤ} {n : ℕ}

variable {s : Level} {c : Ten.Input Card} {z : Live.Stamp}

def copyOrKeep (s : Level) (c : Ten.Input Card) (k l : Bool) (f : Live.Field) (z : Live.Stamp) :=
  c.center.mail k l f = some z ∨
    ((Live.incoming s c k l f).letter = some z ∧
     Live.before .guarded c.center.here k l (some z) k = true)

theorem coastSource (read : carrying s k l c f = some z) :
    copyOrKeep s c k l f z := by
  rw [Drain.carrying,Live.move] at read
  split_ifs at read
  · contradiction
  · rename_i hit
    simp only [Bool.and_eq_true] at hit
    have earlier := hit.1.1.1
    cases eq : (Live.incoming s c k l f).letter with
    | none => rw [eq] at read;contradiction
    | some p =>
      rw [eq] at read earlier
      cases Option.some.inj (show some p = some z from read)
      exact .inr ⟨eq,earlier⟩
  exact .inl read

theorem originStep (read : Live.sent s .guarded c k l f = some z) :
    copyOrKeep s c k l f z ∨ (l = false ∧ Live.issued c.center.here f = z) := by
  cases l
  case true => exact .inl (coastSource read)
  change ((Live.post s .guarded c k f).getD (Live.move s .guarded c k false f)).replace
    (c.center.mail k false f) = some z at read
  cases m : Live.post s .guarded c k f with
  | none =>
    rw [m,Option.getD_none] at read
    exact .inl (coastSource read)
  | some p =>
    rw [m] at read
    dsimp only [Live.post] at m
    split at m
    · contradiction
    split at m
    · split at m
      · cases m
        exact .inr ⟨rfl,Option.some.inj read⟩
      contradiction
    split at m
    · cases m;contradiction
    split at m
    · cases m; exact .inl (.inl read)
    contradiction

theorem stampedOK {p : Token} (fit : (Store.header s).optional.ok
    (some (Drain.packet s k l p))) (o : Bool) :
    (Store.header s).optional.ok (some (Drain.packet s k o p)) := by
  intro b eq
  cases Option.some.inj eq
  have h := fit _ rfl
  exact ⟨h.1,h.2.1,h.2.2.1,trivial,trivial⟩
end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

