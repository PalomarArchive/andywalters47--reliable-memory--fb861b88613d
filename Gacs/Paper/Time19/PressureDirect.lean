module

public import Gacs.Paper.Time19.PressureReadSame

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

theorem common_proof : Common := by
  intro seed g e c b cap clear
  suffices ∀ n : ℕ, ∀ t : Time, ⌊t⌋₊ = n → t ≤ b → common e c t from this _ b rfl le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t date hi
    apply readSame seed g e c t
    apply orderedBefore seed g e c t (hi.trans cap) (clear.earlier hi)
    intro u before older
    exact ih _ (older.trans_eq date) u rfl (before.trans hi)

theorem ordered (seed : Seeded) (cap : b ≤ e.stop) (clear : steady e c b) :
    Ordered e c b :=
  orderedBefore seed g e c b cap clear
    (fun u hi _ => common_proof seed g e c u (hi.trans cap) (clear.earlier hi))

theorem ordinaryRead (seed : Seeded) (cap : b ≤ e.stop) (clear : steady e c b) :
    ¬atypical e c b :=
  (quiet seed g e c b cap clear (common_proof seed g e c b cap clear)).2

theorem direct : Direct := by
  intro seed g e y n loss last c
  rcases serious seed g e y n loss last with out|⟨i,q,m,price,w,win|⟨t,before,odd⟩⟩
  · exact .inl out
  · exact .inr ⟨i,q,m,price,w,win⟩
  have paid := w.before.le.trans ((Nat.cast_le.mpr (Nat.succ_le_succ price)).trans last)
  exact (ordinaryRead seed (before.trans paid) (w.base.earlier before) odd).elim

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
