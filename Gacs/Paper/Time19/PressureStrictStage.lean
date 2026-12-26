module

public import Gacs.Paper.Time19.PressureTagRing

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

theorem throughTag (init : j.startBirth) (loc : LocalInput j.trial p.orbit j.n x j.w)
    (space : anchored j x c) (paid : t ≤ byFinish p.plan j.n + 3*j.s.high) :
    tagRing j c t := by
  suffices ∀ n : ℕ, ∀ v : Time, ⌊v⌋₊ = n →
      v ≤ byFinish p.plan j.n + 3*j.s.high → tagRing j c v from this _ t rfl paid
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v date byThen z addr live
    obtain ⟨q,older,delay,on,act⟩ := priorGerm init loc space byThen live
    have prev := ih _ (older.trans_eq date) q rfl ((le_self_add.trans delay).trans byThen)
    exact prev.step on act live addr

theorem strictStage : StrictStage := by
  intro seed g e y space t inside live
  let a := (e.j.data y t).core.val.addr
  have belt : between e.j e.x y := by simpa only [own] using coreBelt e.j space a a
  have old := throughTag (seed g e.j) e.waiting.1 (belt.housed a)
    ((inside.trans e.time).trans le_self_add) a (by rw [col,own])
  rw [col,own] at old
  exact old live
end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
