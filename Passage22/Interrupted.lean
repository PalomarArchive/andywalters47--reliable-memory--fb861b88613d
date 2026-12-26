module

public import Passage22.Intact

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 6000

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v d : Time} {x y z o : ℤ} {n k l m : ℕ} {i q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)
variable {w f : Time}

theorem lift_broken_arm (dry : j.clearBand o d f) (deep : ¬j.fresh d v) (hi : v ≤ f)
    (stamp : switch j.h x w) (st : Seven.nextSwitch j.h x w v)
    (same : j.h x u = j.h x w)
    (lag : u+j.s.low/4 ≤ v) (near : v ≤ u+j.s.high)
    (act : Control.Follows (j.inputAt x u) (j.data x v))
    (now : j.liftOK o a ⟨x,v⟩ k)
    (out : (headAt j.r j.h ⟨x,v⟩).kind ≠ .member)
    (jump : b+1000*j.s.high ≤ t)
    (read : ∀ y l, j.liftOK o a ⟨y,u⟩ l → j.liftPrice b ⟨y,u⟩ l 0) :
    j.liftPrice t ⟨x,v⟩ k (j.calls x v) := by
  rcases (j.arm_back dry deep hi now.1 out stamp st).2 with was|⟨off,_⟩
  · exact j.lift_arm act now out same lag near was jump (read x k)
  have on := (j.late_prior dry deep hi now.1 st).1
  have sleep : (j.data x w).kind = .latent :=
    by_contradiction fun n => off ⟨(p.present j.n _).mp on,n⟩
  apply j.lift_raise (j.lift_birth now lag near act _ out read) (le_self_add.trans jump)
  unfold data
  rw [same]; exact sleep

end Stage
end
end Gacs.Paper.Frontier
