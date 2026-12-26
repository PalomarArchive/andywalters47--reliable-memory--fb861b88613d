module

public import Cont.Stagelaw
public import Cont.March

/-! **An old germ offers no birth.** The wish of a germ for a further germ is written from an age below `stopAt` (`germWants`), and
one call raises an age by at most one. So the "young" input of the arm holds on the stage by itself. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

theorem actor_germ {s : Level} {v : Control.S s} {j : Bool} (e : (Control.actor v).wish j = .germ) : v.2.wish j = .germ := by
  change (if _ then Kind.latent else v.2.wish j) = _ at e
  split at e
  · exact Kind.noConfusion e
  · exact e

/-- One call. -/
theorem germ_call {s : Level} {i : Ten.Input (Control.S s)} {d : Control.D s} {k : Bool} (f : Control.Follows i d)
    (g : d.kind = .germ) (w : d.wish k = .germ) : d.repair.age.val ≤ stopAt s := by
  have lv : d.kind.live := by simp [g,Kind.live]
  have hf := f
  obtain ⟨x,rfl⟩ := f.on lv.1
  have w' : wishStep i k = .germ := by
    unfold put at w
    split at w <;> exact w
  unfold wishStep at w'
  have gw : germWants i.center.2.sprout k := by
    split_ifs at w' with h1 h2 h3
    exact h2
  have gk : i.center.2.kind = .germ := gw.1
  have t := tread_step hf (by simp [gk,Kind.live]) lv (by rw [g]; exact fun h => Kind.noConfusion h)
  have a : i.center.2.repair.age.val < stopAt s := gw.2.2.2.1
  have t1 := tread_low (put (assembled i (change i)) x)
  have t2 := tread_high i.center.2
  omega

variable {p : Design} {d : ℝ} {j : Stage p d} {y : ℤ} {q a : Time} {k : Bool}

/-- **A germ in sight which wishes a germ is not above `stopAt`.** -/
theorem germ_mute (warm : j.M.P.upper < a) (late : a+j.M.P.upper ≤ q) (clear : ∀ τ, a ≤ τ → τ ≤ q → guard j.M j.h y τ true)
    (g : (j.data y q).kind = .germ) (w : (Control.actor (j.cell (j.h y q))).wish k = .germ) :
    (j.data y q).core.val.age.val ≤ stopAt j.s := by
  have legal := j.ground.regular
  have pos : 0 < j.M.P.upper := j.M.P.pos.trans_le j.M.P.ordered
  by_contra! high
  let P := fun z : j.L.S => ¬((j.cell z).2.kind = .germ ∧ (j.cell z).2.wish k = .germ ∧ stopAt j.s < (j.cell z).2.core.val.age.val)
  have bad : ¬P (j.h y q) := fun h => h ⟨g,actor_germ w,high⟩
  obtain ⟨b,rfl⟩ : ∃ b, q = b+j.M.P.upper := ⟨q-j.M.P.upper,(tsub_add_cancel_of_le (le_add_self.trans late)).symm⟩
  have ab : a ≤ b := le_of_add_le_add_right late
  have live : ∀ v, ¬P (j.h y v) → j.M.L.present (j.h y v) := fun v h => (p.present j.n _).mpr (by
    have e := (not_not.mp h).1
    exact fun c => Kind.noConfusion (e.symm.trans c))
  obtain ⟨v,bv,vq,sv,bv'⟩ : ∃ v, b < v ∧ v ≤ b+j.M.P.upper ∧ switch j.h y v ∧ ¬P (j.h y v) := by
    by_cases all : ∀ v, b ≤ v → v ≤ b+j.M.P.upper → ¬P (j.h y v)
    · obtain ⟨v,vq,qv,sv⟩ := Fourteen.last_switch j.ground.tests
        (fun u uq h => live u (all u (le_of_add_le_add_right h) uq))
        (fun u uq h => clear u (ab.trans (lt_of_add_lt_add_right h).le) uq) le_add_self
      exact ⟨v,lt_of_add_lt_add_right qv,vq,sv,all v (lt_of_add_lt_add_right qv).le vq⟩
    · obtain ⟨r,br,rq,good⟩ : ∃ r, b ≤ r ∧ r ≤ b+j.M.P.upper ∧ P (j.h y r) := by
        by_contra no
        exact all fun v v1 v2 good => no ⟨v,v1,v2,good⟩
      obtain ⟨v,rv,vq,sv,nv,_⟩ := Seventeen.firstExit legal.right legal.finite rq good bad
      exact ⟨v,br.trans_lt rv,vq,sv,nv⟩
  have av := ab.trans_lt bv
  have gv := clear v av.le vq
  have onv := live v bv'
  obtain ⟨e1,e2,e3⟩ := not_not.mp bv'
  obtain ⟨w₁,c,i,_⟩ := prior legal.finite (zero_le.trans_lt av) sv
  by_cases onw : j.M.L.present (j.h y w₁)
  · obtain ⟨u,_,_,_,_,made⟩ := observation j.ground.tests legal.right legal.finite c i onw gv
    exact absurd (germ_call (j.physical (atTime j.h u) y _ made) e1 e2) (not_le.mpr e3)
  · have l := stage_word (j := j) (warm.trans av) gv ⟨onv,j.h y w₁,⟨w₁,i.1,fun τ l1 l2 => throughout legal.right i l1.le l2⟩,onw⟩
    exact Kind.noConfusion ((l.2.2.1 k).symm.trans e2)

end
end Gacs.Paper.SteadyBirth
