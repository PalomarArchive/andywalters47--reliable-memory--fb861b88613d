module

public import Gacs.Paper.Time19.PressureBranch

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

theorem lineage : Lineage := by
  intro seed g e c b cap clear i alive off
  suffices ∀ n : ℕ, ∀ v : Time, ⌊v⌋₊ = n → v ≤ b → stands e c i v →
      ∃ k r, closer e c i k r v from this _ b rfl le_rfl alive
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v date hi st
    obtain ⟨q,older,lag,present,read,hist⟩ := previous (seed g e.j) (clear i v hi st).1
      (hi.trans cap) st.on
    change Follows (atCol e.j c i.val q) (col e.j c i.val v) at read
    have before : q ≤ v := le_self_add.trans lag
    rcases previousKind read (((installed g).present _ _).mp present) st.on with prior|lat
    · have was : stands e c i q :=
        hist.stood st ⟨prior,(congrArg Subtype.val (captured read prior st.on).1).symm.trans st.addr⟩
      obtain ⟨k,r,old⟩ := ih _ (older.trans_eq date) q rfl (before.trans hi) was
      exact ⟨k,r,old.carry seed before (hi.trans cap) (clear.earlier hi) was st⟩
    exact donorCloser seed (hi.trans cap) (clear.earlier hi) st read lat hist off

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
