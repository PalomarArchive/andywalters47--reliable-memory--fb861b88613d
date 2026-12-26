module

public import Gacs.Paper.Time19.PressureExtends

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

theorem recordNext (seed : Seeded) (cap : b ≤ e.stop) (clear : steady e c b)
    (later : stands e c i t) (read : Follows (atCol e.j c i.val q) (col e.j c i.val t))
    (present : e.j.present (body e.j c i.val) q)
    (hist : Step e (body e.j c i.val) q t) (endAt : t ≤ b) (prev : recorded e c q)
    (r : Bool) : provenance e c i t r ∧
      ∀ u ≤ t, stands e c i u → further r (limitAt e c i u r) (limitAt e c i t r) := by
  have before := hist.lt
  have gap := hist.either
  have prior : stands e c i q ∨ (col e.j c i.val q).kind = .latent := by
    rcases previousKind read (((installed g).present _ _).mp present) later.on with old|lat
    · exact .inl (hist.stood later ⟨old,(congrArg Subtype.val (captured read old later.on).1).symm.trans later.addr⟩)
    exact .inr lat
  constructor
  · rcases prior with st|lat
    · exact incoming st later read hist prev r
    rcases bornEnd lat later read hist r with own|⟨k,pos,st,eq,hue⟩
    · exact .inl own
    exact .inr ⟨k,q,pos,before,st,eq,hue⟩
  intro u dt was
  rcases le_total u q with old|fresh
  · have st := clear.stay seed cap was old (before.le.trans endAt)
    exact ((prev i st r).2 u old was).trans
      (heldEndpoint seed cap clear st later read before endAt prev r)
  rcases gap u ⟨fresh,dt⟩ with back|here
  · rw [limitAt.eq back]
    exact heldEndpoint seed cap clear (hist.atRead later was back) later read before endAt prev r
  rw [limitAt.eq here]
  exact further.refl _ _

theorem endpointTrace : EndpointTrace := by
  intro seed g e c b cap clear
  suffices ∀ n : ℕ, ∀ t : Time, ⌊t⌋₊ = n → t ≤ b → recorded e c t from
    fun t endAt => this _ t rfl endAt
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t date endAt i st
    obtain ⟨u,older,lag,present,read,hist⟩ := previous (seed g e.j) (clear i t endAt st).1
      (endAt.trans cap) st.on
    have pos := (limits e.j.s).2.2.1
    have earlier := lt_of_lt_of_le (lt_add_of_pos_right u (by positivity)) lag
    exact recordNext seed cap clear st read present hist endAt
      (ih _ (older.trans_eq date) u rfl (earlier.le.trans endAt))

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
