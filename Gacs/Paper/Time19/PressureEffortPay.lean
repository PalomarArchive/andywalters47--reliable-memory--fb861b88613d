module

public import Gacs.Paper.Time19.PressureEffortSwitch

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

def met (s : Level) (a t : Time) (A n : ℕ) :=
  t + ageTime s A ≤ a + ((n+p₁:ℕ):Time)*s.high

namespace met

variable {s : Level} {a : Time} {A m n : ℕ}

theorem start (dt : t ≤ a+s.high) (init : p₁*A ≤ n) : met s a t A n := by
  have enough : 1 + (p₁:Time)*A ≤ ((n+p₁:ℕ):Time) := by
    have bound : 1 + p₁*A ≤ n+p₁ := by
      have : 1 ≤ p₁ := by decide
      omega
    exact_mod_cast bound
  calc
    t + ageTime s A ≤ a+s.high+ageTime s A := add_le_add_left dt _
    _ = a + (1+(p₁:Time)*A)*s.high := by unfold ageTime;ring
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right enough zero_le) _

theorem delay (paid : met s a u A n) (dt : t ≤ u+s.high) (dn : n+1 ≤ m) :
    met s a t A m := by
  have more : ((n+p₁:ℕ):Time)+1 ≤ ((m+p₁:ℕ):Time) := by
    have bound : n+p₁+1 ≤ m+p₁ := by omega
    exact_mod_cast bound
  calc
    t + ageTime s A ≤ u+s.high+ageTime s A := add_le_add_left dt _
    _ = u + ageTime s A+s.high := by ring
    _ ≤ a + ((n+p₁:ℕ):Time)*s.high+s.high := add_le_add_left paid _
    _ = a + (((n+p₁:ℕ):Time)+1)*s.high := by ring
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right more zero_le) _

end met

theorem closeEffort (seed : Seeded) (ok : Ordered e c b) (mid : k.val = center e.j.s)
    (core : stands e c k u) (early : u ≤ b) (st : stands e c i b)
    (paid : ∀ v, u ≤ v → v ≤ b → switch e.j.h (body e.j c i.val) v → stands e c i v →
      met e.j.s u v (datedAge e c k u) (effort e c i v)) :
    met e.j.s u b (datedAge e c k u) (effort e c i b + 1) := by
  let j := e.j
  let y := body e.j c i.val
  obtain ⟨v,prior,sw,eq,last⟩ := Thirteen.latest j.ground.regular.right
    j.ground.regular.finite y b
  change j.h y b = j.h y v at eq
  have space := (ok.clear i b le_rfl st).1
  have live := st.since prior last
  have on : j.present y v := ((installed g).present _ _).mpr
    (live.on.trans_ne (by decide : Kind.germ ≠ .vac))
  obtain ⟨w,nxt,price⟩ := nextAt (j:=j) on (dayGuard e.waiting.1 space.inside
    (((prior.trans ok.cap).trans e.time).trans le_self_add))
  have dt : b ≤ v+j.s.high := le_trans (le_of_not_ge fun wb =>
    nxt.1.not_ge (last w wb nxt.2.1)) price
  rcases le_total u v with before|after
  · exact (paid v before prior sw live).delay dt (Nat.succ_le_succ (effortLater seed ok prior eq))
  exact met.start (dt.trans (add_le_add_left after _))
    ((effort.base seed ok st mid core early).trans (Nat.le_succ _))

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
