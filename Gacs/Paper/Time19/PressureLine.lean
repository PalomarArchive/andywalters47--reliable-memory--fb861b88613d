module

public import Gacs.Paper.Time19.PressureCalmAt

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

def interiorAddr (a b z : ℤ) := (a ≤ z ∧ z ≤ b) ∨ (b ≤ z ∧ z ≤ a)

theorem Ordered.cover (ok : Ordered e c u) (seed : Seeded) (st : stands e c i u)
    {z : ℤ} (within : interiorAddr i.val (center e.j.s) z) :
    ∃ k : Address e.j.s, stands e c k u ∧ k.val = z := by
  suffices ∀ n : ℕ, ∀ i : Address e.j.s, drift e.j.s i = n → stands e c i u →
      interiorAddr i.val (center e.j.s) z → ∃ k : Address e.j.s, stands e c k u ∧ k.val = z from
    this _ i rfl st within
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro j dist active span
    by_cases same : j.val = z
    · exact ⟨j,active,same⟩
    have off : j.val ≠ center e.j.s := by unfold interiorAddr at span;omega
    obtain ⟨a,d,close⟩ := lineage seed g e c u ok.cap ok.clear j active off
    have less := close.drift active
    refine ih _ (by omega) a rfl close.2.2.1 ?_
    have face := close.1
    have label := close.2.1
    unfold outward at face
    rw [active.addr] at face
    change (if (!d) then center e.j.s < j.val else j.val < center e.j.s) at face
    unfold interiorAddr at span ⊢
    cases d <;> simp [sign] at face label <;> omega

theorem Ordered.inside (ok : Ordered e c u) (seed : Seeded)
    (left : stands e c i u) (right : stands e c k u) {z : ℤ} (h : interiorAddr i.val k.val z) :
    ∃ m : Address e.j.s, stands e c m u ∧ m.val = z := by
  by_cases low : interiorAddr i.val (center e.j.s) z
  · exact ok.cover seed left low
  exact ok.cover seed right (by unfold interiorAddr at *;omega)

def stepsApart {s : Level} (i j : Address s) := |i.val-j.val|.toNat

theorem Ordered.toward (ok : Ordered e c u) (seed : Seeded)
    (left : stands e c i u) (right : stands e c k u) (h : ¬further r k.val i.val) :
    ∃ m : Address e.j.s, stands e c m u ∧ m.val = i.val+sign r ∧
      stepsApart i k = stepsApart m k + 1 := by
  have within : interiorAddr i.val k.val (i.val+sign r) := by
    unfold interiorAddr
    cases r <;> simp [further,sign] at h ⊢ <;> omega
  obtain ⟨m,st,p⟩ := ok.inside seed left right within
  refine ⟨m,st,p,?_⟩
  unfold stepsApart
  rw [p]
  cases r <;> simp [further,sign] at h ⊢ <;> grind [abs_of_nonneg,abs_of_nonpos]

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
