module

public import Gacs.Paper.Frontier.ReceiptFile

/-! §18.1. When the incoming sending lane is empty the only possible fresh nonempty post is the local one, released by the forward position or a front end. Both signs refer to the same oriented coordinate. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Mail
variable {s : Level} {k : Bool} {q : Ten.Input Card} {f : Live.Field} {z : Live.Stamp} {i : ℕ}

def ownLabel (s : Level) (k : Bool) (i : ℕ) (z : Live.Stamp) :=
  (z.origin:ℤ) = Live.Mail.place s k i ∧ (z.target:ℤ) = Live.Mail.place s k i

def ownSlot (s : Level) (k : Bool) (i : ℕ) (v : Live.Letter) :=
  ∀ z, v = some z → ownLabel s k i z

theorem ownEmpty (s : Level) (k : Bool) (i : ℕ) : ownSlot s k i none :=
  fun _ eq => False.elim (by contradiction)

theorem emitted (on : i < s.Q) (eq : q.center.here.addr = Live.Mail.place s k i) :
    ownLabel s k i (Live.issued q.center.here f) := by
  have pos : Live.Mail.within s i := by unfold Live.Mail.within;omega
  unfold ownLabel Live.issued
  rw [eq]
  exact ⟨Int.toNat_of_nonneg (onto s k pos).1,Int.toNat_of_nonneg (onto s k pos).1⟩

theorem noMove (incomingEmpty : (incoming s q k false f).letter = none)
    (wrote : sent s .guarded q k false f = some z) :
    q.center.mail k false f = some z ∨
      (z = Live.issued q.center.here f ∧ release s q k f = true) := by
  change ((post s .guarded q k f).getD (Live.move s .guarded q k false f)).replace
    (q.center.mail k false f) = some z at wrote
  have plain (eq : post s .guarded q k f = none) : q.center.mail k false f = some z := by
    rw [eq,Option.getD_none,Live.move] at wrote
    split_ifs at wrote
    · contradiction
    · rw [incomingEmpty] at wrote
      contradiction
    exact wrote
  cases p : post s .guarded q k f with
  | none => exact Or.inl (plain p)
  | some z' =>
    rw [p] at wrote
    dsimp only [post] at p
    split at p
    · contradiction
    split at p
    · split at p
      · rename_i fire
        cases p
        exact Or.inr ⟨(Option.some.inj wrote).symm,fire⟩
      contradiction
    split at p
    · cases p;contradiction
    split at p
    · cases p; exact Or.inl wrote
    contradiction

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

