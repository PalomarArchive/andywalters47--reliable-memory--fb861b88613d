module

public import Gacs.Paper.Uniform.LiveMailStore
public import Gacs.Paper.Uniform.LiveMailSeam

/-! §§18.3–19.4 before the first Compute. Initial conditions
are on the physical old line. No data or delivery is assumed
in the receiving registers. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave
open Twelve Seventeen Template Access Mail
open scoped Classical Template.Eval
noncomputable section

variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t : ℕ}

def Seed.memo (v : Literal p m) (d : Seed s) (x : ℤ) (t : ℕ) (i : ℤ) :=
  (current (d.site v x t i)).old

/-- Startup for a healthy tiled call. The single funded
sample only supplies the size of this level's calendar. -/
structure EmptyMail (v : Literal p m) (d : Seed s) : Prop where
  cost : ∃ y : Triple s, Funded v (task y)
  mode : p.mode = .guarded
  cold : d.base = 0
  rack : ∀ x, Turn.seat s.next x = 0 → ∀ i, inside s.next i →
    ∀ k l f, (d.memo v x 0 i).rack k l f = none
  latch : ∀ x, Turn.seat s.next x = 0 → ∀ i, inside s.next i →
    (d.memo v x 0 i).latch = {}

namespace EmptyMail
variable (h : EmptyMail v d) (a : t ≤ 132*s.next.process)
include h a

theorem installed (x i : ℤ) :
    ∃ z, d.memo v x (t+1) i =
      Store.load s.next z (Store.store s.next (p.call (d.site v x t i).blur).effect.mail) := by
  obtain ⟨y,b⟩ := h.cost
  have e := d.initialClock v a
  have g : Boot.live (d.site v x t i) := by
    unfold Boot.live
    rw [Seed.member e]; decide
  have f := (Control.with_result (d.site v x t i).old
    (d.site v x t i).old.center.2.result).remains g
  rw [Control.put_kind] at f
  obtain ⟨j,eq⟩ := d.previous v x t i
  have w := v.scalar_written (extra m) (suffix m) _ j (b.shape _ rfl)
    (Seed.clean e _ _) f g.1 le_rfl
  let r := d.site v x (t+1) i
  refine ⟨Access.panel .center r,?_⟩
  change Store.replace (Access.panel .center r)
    ((Store.format s.next).get (Access.inner .center r % 2^Store.size s.next)) = _
  have u : Access.inner .center r % 2^Store.size s.next =
      Store.store s.next (p.call (d.site v x t i).blur).effect.mail := by
    unfold r
    rw [eq]
    exact w
  rw [u,Store.load,Nat.mod_eq_of_lt (Store.fits _ _)]

end EmptyMail

end
end Gacs.Paper.Uniform.Live.Desk.Wave
