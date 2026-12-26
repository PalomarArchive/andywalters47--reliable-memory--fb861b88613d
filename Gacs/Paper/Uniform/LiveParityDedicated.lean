module

public import Gacs.Paper.Uniform.LiveParitySwept

/-! §§13.3,19.1. The entire low copy and high check
program respects the per-pulse old-source rule and uses only
the assigned data and parity registers. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}

namespace Pulse
variable {N z src dst home : ℕ} {f : ℕ → Orders}

theorem combine {A B : Job} (h : ∀ z, safe N (A z)) (j : ∀ z, safe N (B z)) :
    ∀ z, safe N (thenJob n A B z) := by
  intro t
  unfold thenJob; by_cases b : t < n
  · simp only [ite_eq_left b];exact h _
  simp only [ite_eq_right b];exact j _

theorem transfer (h : own src) (d : own dst) (e : src ≠ dst) :
    ∀ z, safe N (place src dst z) := fun _ _ b => copy b rfl d h e

theorem separate (h : vacant k) : k ≠ carrier ∧ k ≠ result := by
  unfold vacant left result at h
  unfold carrier result;omega

structure Dedicated (a : Shape) (lo : ℕ) : Prop where
  width : 0 < a.W
  lanes : 0 < a.P
  fit : (a.n+8)*(a.P*a.W) ≤ a.N
  slots : a.Slots lo
  src : own a.src
  dst : own a.dst
  low : own lo

theorem dedicated {a : Shape} {lo : ℕ} (o : Dedicated a lo) :
    ∀ z, safe a.N (a.phase lo z) := by
  have l := separate o.slots.free.1
  have h := separate o.slots.safe.1
  apply combine (transfer o.src o.low o.slots.fresh.symm)
  apply combine
  · apply combine
    · exact fun _ => route o.src l.1 _
    exact transfer (by unfold own result;omega) (by unfold own held;omega) (by decide)
  intro t
  unfold Shape.stage
  apply combine
  · apply combine
    · exact fun _ => value o.width o.lanes o.fit _ _
    exact transfer (by unfold own result;omega) (by unfold own ready;omega) (by decide)
  apply combine
  · exact fun _ => route (by unfold own ready;omega) (by decide) _
  intro _ i b
  by_cases q : a.target i = t/a.checkCost
  · apply copy (src:=result) (dst:=a.dst) b _ o.dst (by unfold own result;omega) h.2.symm
    simp only [Shape.unload,ite_eq_left q]
  exact quiet (by simp only [Shape.unload,ite_eq_right q])


end Pulse

end
end Gacs.Paper.Uniform.Live.Parity

