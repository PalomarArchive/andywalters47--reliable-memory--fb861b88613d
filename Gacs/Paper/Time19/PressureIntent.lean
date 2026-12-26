module

public import Gacs.Paper.Time19.PressureMask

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
variable {t : Time} {x y : ℤ} {r : Bool}

theorem priorAged (init : e.j.startBirth) (space : coreGuard (installed g).plan e.j.n e.x y)
    (byThen : t ≤ e.stop) (here : (e.j.data y t).kind ≠ .vac) (aged : ¬Control.firstRead (e.j.data y t)) :
    ∃ q, ⌊q⌋₊ < ⌊t⌋₊ ∧ q+e.j.s.low/4 ≤ t ∧
      e.j.present y q ∧ Follows (sight e.j y q) (e.j.data y t) := by
  let a := (e.j.data y t).core.val.addr
  have belt : between e.j e.x y := by simpa only [own] using coreBelt e.j space a a
  have h := priorOld (i:=a) init e.waiting.1 (belt.housed a)
    ((byThen.trans e.time).trans le_self_add) (by rw [col,own];exact here) (by rw [col,own];exact aged)
  simpa only [atCol,col,own] using h

theorem priorHere (init : e.j.startBirth) (space : coreGuard (installed g).plan e.j.n e.x y)
    (byThen : t ≤ e.stop) (live : (e.j.data y t).kind.live) :
    ∃ q, ⌊q⌋₊ < ⌊t⌋₊ ∧ q+e.j.s.low/4 ≤ t ∧
      e.j.present y q ∧ Follows (sight e.j y q) (e.j.data y t) :=
  priorAged init space byThen live.1 fun h => live.2 h.1

/-- A germ near the round shows its own color. -/
theorem calmInk (seed : Seeded) (space : coreGuard (installed g).plan e.j.n e.x y) (byThen : t ≤ e.stop)
    (on : (e.j.data y t).kind = .germ) : (e.j.data y t).raise = (e.j.data y t).core.val.color := by
  have live : (e.j.data y t).kind.live := by rw [on];decide
  obtain ⟨q,_,delay,_,act⟩ := priorHere (seed g e.j) space byThen live
  refine sends_ink act (fun m => ?_) on
  have m' : (e.j.data y q).kind = .member := m
  have l : (e.j.data y q).kind.live := by rw [m'];decide
  exact Kind.noConfusion (m'.symm.trans (noMembers seed g e y space q ((le_self_add.trans delay).trans byThen) l))

theorem intend {s : Level} {i : Input (Control.S s)} {d : D s}
    (step : Follows i d) (old : i.center.2.kind = .germ ∨ i.center.2.kind = .latent)
    (live : d.kind.live) (r : Bool) :
    d.sprout.wish r = .latent ∨ d.sprout.wish r = .germ := by
  obtain ⟨x,eq⟩ := step.on live.1
  rw [eq,put_sprout]
  have gate (k : Kind) (v : Prop) [Decidable v] (h : k = .latent ∨ k = .germ) :
      (if v then Kind.latent else k) = .latent ∨ (if v then Kind.latent else k) = .germ := by
    split
    · exact .inl rfl
    exact h
  apply gate (wishStep i r) _
  rw [Series.localWish old]
  split <;> simp

theorem orders (seed : Seeded) (space : near (installed g).plan e.j.n e.x y)
    (byThen : t ≤ e.stop) (r b : Bool) :
    ((sight e.j y t).side r).2.sprout.wish b = .latent ∨
    ((sight e.j y t).side r).2.sprout.wish b = .germ := by
  rcases actualSide e.j y t r with vacancy|⟨z,close,live,eq⟩
  · rw [vacancy]; exact .inl rfl
  rw [eq]
  have belt := nextInside _ space close
  obtain ⟨q,_,delay,on,act⟩ := priorHere (seed g e.j) belt byThen live
  apply intend act _ live
  by_cases h : (e.j.data z q).kind = .latent
  · exact .inr h
  exact .inl (noMembers seed g e z belt q ((le_self_add.trans delay).trans byThen)
    ⟨((installed g).present _ _).mp on,h⟩)
/-- No claim of an arm is timed at a live cell near the round. -/
theorem calmTimer (seed : Seeded) (space : near (installed g).plan e.j.n e.x y)
    (byThen : t ≤ e.stop) (live : (e.j.data y t).kind.live) (b d : Bool) :
    (e.j.data y t).growWait b d = loaded _ := by
  have belt : coreGuard (installed g).plan e.j.n e.x y := by
    have pos : 0 < big (installed g).plan e.j.n := by
      exact_mod_cast (scales_pos (installed g).plan.large (e.j.n+1)).1
    unfold near at space
    rw [coreGuard,abs_le]
    omega
  obtain ⟨q,_,delay,_,act⟩ := priorHere (seed g e.j) belt byThen live
  let i := sight e.j y q
  have ex : ¬extRequest i b d := by
    intro old
    have u : ((sight e.j y q).side b).2.sprout.wish (!b) = Fourteen.ext d (!b) := old.2.2.2.1
    rcases orders seed space ((le_self_add.trans delay).trans byThen) b (!b) with a|a <;>
      cases d <;> rw [a] at u <;> contradiction
  obtain ⟨x,eq⟩ := act.on live.1
  have tick : growTick i b d = loaded _ := by
    have no : ¬dueExt i b d := fun old => ex old.1
    simp [growTick,ex,no,cancel]
  rw [eq]
  have same : (put (assembled i (change i)) x).growWait = (assembled i (change i)).growWait := by
    unfold put; split <;> rfl
  rw [show (put (assembled (sight e.j y q) (change (sight e.j y q))) x).growWait = _ from same]
  change (if (change i).kind = .latent ∨ i.center.2.kind.live then growTick i
    else fun _ _ => loaded _) b d = _
  split
  · exact tick
  rfl

/-- So the germ senders of a round stay bold. -/
theorem boldHere (seed : Seeded) (space : ∀ z, Ten.nearSide e.j.M.B y r z → near (installed g).plan e.j.n e.x z)
    (like : kin (sight e.j y t) r) (byThen : t ≤ e.stop) : e.j.issuer.bold (atTime e.j.h t) y r = true := by
  refine decide_eq_true ⟨fun d => .inr ?_,like⟩
  change ¬urged d ((sight e.j y t).side r).2 r
  rcases actualSide e.j y t r with vacancy|⟨z,close,live,eq⟩
  · rw [vacancy]
    exact fun h => h rfl
  rw [eq]
  exact fun h => h (calmTimer seed (space z close) byThen live r d)

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
