module

public import Gacs.Paper.Time19.PressureLowMarch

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

theorem rewind (seed : Seeded) (cap : b ≤ e.stop) (clear : steady e c b)
    (st : stands e c i b) (P : Time → Prop) (meter : D e.j.s → ℕ)
    (start : P b) (count : meter (col e.j c i.val b) = 1)
    (back : ∀ t ≤ b, ∀ u < t, P t → stands e c i t → meter (col e.j c i.val t) ≤ 12 →
      (col e.j c i.val u).kind ≠ .vac →
      Follows (atCol e.j c i.val u) (col e.j c i.val t) →
      (col e.j c i.val u).kind = .germ ∧ P u ∧
      meter (col e.j c i.val u) = meter (col e.j c i.val t) + 1) :
    ∃ t, Probe e c i b t ∧ P t := by
  suffices ∀ n : ℕ, ∀ t ≤ b, b < t+4*e.j.s.high → stands e c i t → P t →
      meter (col e.j c i.val t) + n ≤ 13 →
      t+2*e.j.s.high ≤ b+n*(e.j.s.low/4) → ∃ v, Probe e c i b v ∧ P v by
    have pos : 0 < e.j.s.high := e.j.M.P.pos.trans_le e.j.M.P.ordered
    exact this 12 b le_rfl (lt_add_of_pos_right _ (by positivity)) st start (by omega)
      (add_le_add_right ((limits e.j.s).2.2.2.2.trans_eq (by push_cast;ring)) _)
  intro n
  induction n with
  | zero =>
    intro t _ near active ok _ span
    exact ⟨t,⟨active,by simpa using span,near⟩,ok⟩
  | succ n ih =>
    intro t early near active ok room span
    by_cases enough : t+2*e.j.s.high ≤ b
    · exact ⟨t,⟨active,enough,near⟩,ok⟩
    obtain ⟨u,ut,lag,upper,present,act,hist⟩ := recentRead seed (early.trans cap)
      (clear.earlier early) active
    obtain ⟨was,good,paid⟩ := back t early u ut ok active (by omega)
      (((installed g).present _ _).mp present) act
    refine ih u (ut.le.trans early) ?_ (hist.stood active ⟨was,?_⟩) good (by omega) ?_
    · exact (lt_of_not_ge enough).trans ((add_lt_add_left upper _).trans_eq (by ring))
    · exact (congrArg Subtype.val (captured act was active.on).1).symm.trans active.addr
    apply le_of_add_le_add_right (a := e.j.s.low/4)
    rw [add_right_comm u]
    push_cast at span
    rw [add_mul,one_mul,← add_assoc] at span
    exact (add_le_add_left lag _).trans span

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
