module

public import Gacs.Paper.Time19.PressureDeathAt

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
variable {y : ℤ} {r : Bool} {q t : Time} {k : ℕ}
variable {a : ℤ} {s : ℕ}

theorem markedAt.grid (e : Round g) (y a : ℤ) (u : Time) :
    markedAt e y a u ↔ markedAt e y a ⌊u⌋₊ := by
  have h : e.j.h y u = e.j.h y ⌊u⌋₊ := Nineteen.grid (installed g).qread e.j.w e.j.n y u
  unfold markedAt Stage.data
  rw [h]

theorem remain (seed : Seeded) (space : coreGuard (installed g).plan e.j.n e.x y) (limit : t ≤ e.stop)
    (quiet : ¬Expelled e y a s t) (from₀ : (s:Time) ≤ q) (start : q ≤ t) (old : markedAt e y a q) :
    markedAt e y a t := by
  suffices ∀ n : ℕ, ⌊q⌋₊ ≤ n → (n:Time) ≤ t → markedAt e y a n from
    (markedAt.grid e y a t).mpr (this _ (Nat.floor_mono start) (Nat.floor_le zero_le))
  intro n low
  induction n,low using Nat.le_induction with
  | base => exact fun _ => (markedAt.grid e y a q).mp old
  | succ n low ih =>
    intro paid
    by_contra off
    exact quiet (deathAt seed space ((Nat.le_floor from₀).trans low) paid limit (ih ((Nat.cast_le.mpr (Nat.le_succ _)).trans paid)) off)

theorem Expelled.grow {v : Time} (h : Expelled e y a s q) (dt : q ≤ v) : Expelled e y a s v := by
  obtain ⟨n,u,z,p,price,w⟩ := h
  exact ⟨n,u,z,p,price.trans dt,w⟩

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
