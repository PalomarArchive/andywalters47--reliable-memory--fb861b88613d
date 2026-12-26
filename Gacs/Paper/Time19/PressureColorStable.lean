module

public import Gacs.Paper.Time19.PressureFirstDeathGoal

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
theorem keepsPaint (step : Follows i d) (was : i.center.2.kind = .germ) (on : d.kind = .germ) :
    i.center.2.core.val.color = d.core.val.color := by
  have active : i.center.2.kind.live := by rw [was];decide
  have live : d.kind.live := by rw [on];decide
  have projection := step.head live.1
  rcases (step.survivor active live).2 with keep|⟨_,_,finish⟩
  · rw [keep.2] at projection
    have result := congrArg Head.color projection.symm
    exact result
  have g := step.kind.symm.trans on
  rw [finish] at g
  exact Kind.noConfusion g

variable {g : Goal} {e : Round g}
variable {c : ℤ} {i k : Address e.j.s} {b q t u : Time} {r : Bool}

theorem steady.earlier (clear : steady e c b) (early : t ≤ b) : steady e c t := by
  intro z u dt alive
  obtain ⟨space,no⟩ := clear z u (dt.trans early) alive
  exact ⟨space,fun h => no (h.grow early)⟩

theorem colColor (eq : e.j.h (body e.j c i.val) q = e.j.h (body e.j c i.val) t) :
    (col e.j c i.val q).core.val.color = (col e.j c i.val t).core.val.color := by
  unfold col Stage.data
  rw [eq]

theorem colorStable : ColorStable := by
  intro seed g e c b cap clear i t start first
  suffices ∀ n : ℕ, ∀ v : Time, ⌊v⌋₊ = n → t ≤ v → v ≤ b →
      (col e.j c i.val t).core.val.color = (col e.j c i.val v).core.val.color from
    this _ b rfl first le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v date lo hi
    have st := clear.stay seed cap start lo hi
    obtain ⟨u,older,lag,_,read,hist⟩ := previous (seed g e.j) (clear i v hi st).1
      (hi.trans cap) st.on
    have gap := hist.either
    have before := le_self_add.trans lag
    rcases le_total t u with old|last
    · have was := clear.stay seed cap start old (before.trans hi)
      exact (ih _ (older.trans_eq date) u rfl old (before.trans hi)).trans
        (keepsPaint read was.on st.on)
    rcases gap t ⟨last,lo⟩ with prev|same
    · exact (colColor prev).trans (keepsPaint read (hist.atRead st start prev).on st.on)
    exact colColor same

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
