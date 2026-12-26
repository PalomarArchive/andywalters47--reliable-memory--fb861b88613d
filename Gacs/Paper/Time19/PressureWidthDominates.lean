module

public import Gacs.Paper.Time19.PressureCenterMonotone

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

theorem reachBound (seed : Seeded) (cap : b ≤ e.stop) (clear : steady e c b)
    (book : records e c b f) (pairs : ∀ u ≤ b, pairedAt e c u)
    (st : stands e c i b) (mid : k.val = center e.j.s) :
    drift e.j.s i ≤ sizeAt e c k b := by
  suffices ∀ n : ℕ, ∀ t : Time, ⌊t⌋₊ = n → t ≤ b → stands e c i t →
      drift e.j.s i ≤ sizeAt e c k b from this _ b rfl le_rfl st
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t date hi live
    obtain ⟨q,older,lag,present,read,hist⟩ := previous (seed g e.j) (clear i t hi live).1
      (hi.trans cap) live.on
    change Follows (atCol e.j c i.val q) (col e.j c i.val t) at read
    have before : q ≤ t := le_self_add.trans lag
    have early := before.trans hi
    rcases previousKind read (((installed g).present _ _).mp present) live.on with old|born
    · have was : stands e c i q := hist.stood live ⟨old,
        (congrArg Subtype.val (captured read old live.on).1).symm.trans live.addr⟩
      exact ih _ (older.trans_eq date) q rfl early was
    rcases birthReach seed (hi.trans cap) (clear.earlier hi) live read born hist with
      ⟨centered,_⟩|⟨_,z,prior,small,_⟩
    · simp [drift,centered]
    obtain ⟨active,bound⟩ := coveredSize seed (early.trans cap) (clear.earlier early)
      (book.before early) (pairs q early) prior mid
    exact small.trans (bound.trans (centerMonotone seed cap clear book mid active early))

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
