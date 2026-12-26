module

public import Gacs.Paper.Time19.PressureCenterSize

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

theorem centerNext (seed : Seeded) (cap : b ≤ e.stop) (clear : steady e c b)
    (book : records e c b f) (mid : i.val = center e.j.s)
    (st : stands e c i q) (early : q ≤ b)
    (act : Follows (atCol e.j c i.val q) (col e.j c i.val b)) :
    sizeAt e c i q ≤ sizeAt e c i b := by
  have now := clear.stay seed cap st early le_rfl
  unfold sizeAt
  rw [(readout act st.on now.on).2.2.1]
  unfold sizeStep
  dsimp only
  split
  · exact centerSize seed (early.trans cap) (clear.earlier early) (book.before early) st mid
  exact le_rfl

theorem centerMonotone (seed : Seeded) (cap : b ≤ e.stop) (clear : steady e c b)
    (book : records e c b f) (mid : i.val = center e.j.s)
    (st : stands e c i u) (early : u ≤ b) :
    sizeAt e c i u ≤ sizeAt e c i b := by
  suffices ∀ n : ℕ, ∀ t : Time, ⌊t⌋₊ = n → u ≤ t → t ≤ b →
      sizeAt e c i u ≤ sizeAt e c i t from this _ b rfl early le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t date lo hi
    have later := clear.stay seed cap st lo hi
    obtain ⟨q,older,lag,_,read,hist⟩ := previous (seed g e.j) (clear i t hi later).1
      (hi.trans cap) later.on
    have gap := hist.either
    have before := le_self_add.trans lag
    have step := fun old => centerNext seed (hi.trans cap) (clear.earlier hi) (book.before hi)
      mid old before read
    rcases le_total u q with old|last
    · have was := clear.stay seed cap st old (before.trans hi)
      exact (ih _ (older.trans_eq date) q rfl old (before.trans hi)).trans (step was)
    rcases gap u ⟨last,lo⟩ with prev|same
    · exact (sizeAt.eq prev).trans_le (step (hist.atRead later st prev))
    exact (sizeAt.eq same).le

theorem coveredSize (seed : Seeded) (cap : b ≤ e.stop) (clear : steady e c b)
    (book : records e c b f) (pairs : pairedAt e c b) (st : stands e c i b)
    (mid : k.val = center e.j.s) :
    stands e c k b ∧ sizeAt e c i b ≤ sizeAt e c k b := by
  obtain ⟨z,eq,core,lo,_⟩ := centerAge seed cap clear pairs st
  obtain rfl : z = k := Subtype.ext (eq.trans mid.symm)
  obtain ⟨u,early,old,age⟩ := witnessed seed cap clear core eq _ lo
  refine ⟨core,le_trans ?_ (centerMonotone seed cap clear book eq old early)⟩
  rw [sizeAt,sizeAt,book.width early old,age,book.width le_rfl st]

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
