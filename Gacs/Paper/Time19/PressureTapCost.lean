module

public import Gacs.Paper.Time19.PressureConservative

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)
variable {g : Goal} {e : Round g}
variable {c : ℤ} {i k : Address e.j.s} {b q t u : Time} {r : Bool}
variable {f : ℕ → ℕ}

theorem measured.keep {a w : ℕ} (initial : measured e c i a w u) (seed : Seeded)
    (cap : b ≤ e.stop) (clear : steady e c b) (book : records e c b f)
    (pairs : ∀ u ≤ b, pairedAt e c u) (mid : i.val = center e.j.s)
    (st : stands e c i u) (early : u ≤ b) : measured e c i a w b := by
  suffices ∀ n : ℕ, ∀ t : Time, ⌊t⌋₊ = n → u ≤ t → t ≤ b →
      measured e c i a w t from this _ b rfl early le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t date lo hi
    have later := clear.stay seed cap st lo hi
    obtain ⟨q,older,lag,_,read,hist⟩ := previous (seed g e.j) (clear i t hi later).1
      (hi.trans cap) later.on
    have gap := hist.either
    have before := le_self_add.trans lag
    have step := fun prior old => measured.next (a:=a) (w:=w) prior seed (hi.trans cap)
      (clear.earlier hi) (book.before hi) (fun _ du => pairs _ (du.trans hi))
      mid old before read
    rcases le_total u q with old|last
    · have was := clear.stay seed cap st old (before.trans hi)
      exact step (ih _ (older.trans_eq date) q rfl old (before.trans hi)) was
    rcases gap u ⟨last,lo⟩ with prev|same
    · exact step (initial.eq prev.symm) (hist.atRead later st prev)
    exact initial.eq same.symm

theorem tap.cost (cur : tap e c i u) (seed : Seeded)
    (cap : b ≤ e.stop) (clear : steady e c b) (book : records e c b f)
    (pairs : ∀ u ≤ b, pairedAt e c u) (mid : i.val = center e.j.s)
    (early : u ≤ b) :
    sizeAt e c i b ≤ sizeAt e c i u ∨ datedAge e c i u + 10*sizeAt e c i b ≤ datedAge e c i b := by
  have start : measured e c i (datedAge e c i u) (sizeAt e c i u) u :=
    ⟨(congrArg Fin.val cur.2.1).le,.inl le_rfl⟩
  exact (start.keep seed cap clear book pairs mid cur.1 early).2

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
