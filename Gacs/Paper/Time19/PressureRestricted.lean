module

public import Gacs.Paper.Time19.PressureOnly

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

variable {p : Design} {δ : ℝ} {j : Stage p δ} {x c y : ℤ} {a b t u v q : Time}
  {r : Bool} {i : Address j.s}

theorem beltGerms (init : j.startBirth) (loc : LocalInput j.trial p.orbit j.n x j.w)
    (space : anchored j x c) (belt : ∀ i : Address j.s, between j x (body j c i.val))
    (paid : t ≤ byFinish p.plan j.n + 3*j.s.high) (early : below j.s t) : pureAt j c t := by
  suffices ∀ n : ℕ, ∀ v : Time, ⌊v⌋₊ = n →
      v ≤ byFinish p.plan j.n + 3*j.s.high → below j.s v → pureAt j c v
      from this _ t rfl paid early
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v date byThen low z addr live
    obtain ⟨q,older,delay,on,act⟩ := priorLive init loc space byThen live
    have oldDay := low.back (le_self_add.trans delay)
    have before := (le_self_add.trans delay).trans byThen
    have prev := ih _ (older.trans_eq date) q rfl before oldDay
    exact prev.step (localAge init loc before oldDay (belt z)) on act live addr

variable {g : Goal} {e : Round g}

theorem room1024 (e : Round g) : 1024 ≤ e.j.s.plan.K := by
  refine le_trans ?_ (Ribbon.receiver305 g).cost.ge
  decide

theorem noMembers : NoMembers := by
  intro seed g e y space t inside live
  let i := (e.j.data y t).core.val.addr
  have low : below e.j.s e.stop := earlyStop g e (seed g e.j) (room1024 e)
  have belt := coreBelt e.j space i
  have h : between e.j e.x y := by simpa only [own] using belt i
  have old := beltGerms (seed g e.j) e.waiting.1 (h.housed i) belt
    ((inside.trans e.time).trans le_self_add) (low.back inside) i (by rw [col,own])
  rw [col,own] at old
  exact old live
end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
