module

public import Gacs.Paper.Time19.PressureRecentRead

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
variable {s : Level} {i : Input (Control.S s)} {d : D s} {r : Bool}

theorem latentBoth (act : Follows i d) (prev : i.center.2.kind = .latent)
    (on : d.kind = .germ) : d.death = fresh p₁ ∧ d.marchWait = loaded p₁ := by
  have k := act.kind.symm.trans on
  have new : ¬continuing i (change i) := fun h => h.1.2 prev
  have empty (e : Edit s) (w : Wake i e) (germ : e.kind = .germ) : e.death = fresh p₁ := by
    cases w with
    | hold => exact False.elim (Kind.noConfusion (prev.symm.trans germ))
    | gone => exact False.elim (Kind.noConfusion (show Kind.vac = .germ from germ))
    | member => exact False.elim (Kind.noConfusion (show Kind.member = .germ from germ))
    | start | expand => rfl
  obtain ⟨_,rfl⟩ := act.on (on.trans_ne (by decide : Kind.germ ≠ .vac))
  constructor
  · rw [put_death]
    exact empty _ (change_latent _ act.clean prev) k
  unfold put
  split <;> simp only [Control.assembled,ite_eq_right new,k] <;> rfl

theorem lowOld (act : Follows i d) (prev : i.center.2.kind ≠ .vac)
    (on : d.kind = .germ) (little : d.marchWait.val ≤ 12 ∨ Fourteen.left d.death ≤ 12) :
    i.center.2.kind = .germ := by
  refine (previousKind act prev on).resolve_right fun t => ?_
  obtain ⟨a,b⟩ := latentBoth act t on
  rw [a,b] at little
  exact (by decide : ¬ ((loaded p₁).val ≤ 12 ∨ Fourteen.left (fresh p₁) ≤ 12)) little

theorem timerOld (act : Follows i d) (prev : i.center.2.kind ≠ .vac)
    (on : d.kind = .germ) (little : Fourteen.left d.death ≤ 12) :
    i.center.2.kind = .germ ∧ charged i ∧ Fourteen.left i.center.2.death = Fourteen.left d.death+1 := by
  have was := lowOld act prev on (.inr little)
  have read := (act.survivor (by rw [was];decide) (by rw [on];decide)).1
  unfold timerOut at read
  split at read
  · exact ⟨was,by assumption,Fourteen.drops _ (by decide) read⟩
  rw [←Option.some.inj read] at little
  exact ((by decide : ¬Fourteen.left (fresh p₁) ≤ 12) little).elim

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
