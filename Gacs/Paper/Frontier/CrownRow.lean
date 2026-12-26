module

public import Gacs.Paper.Frontier.CrownGoal

/-! Supply the §16.4 endpoint from the physical observation,
independently of the history of delays leading to it. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage.Pending
variable {p : Design} {δ : ℝ} {j : Stage p δ} (e : j.Pending)

def optionAt (i : Fin j.s.Q) : WatchSeat j.s :=
  ⟨i, if (headAt j.r j.h (e.seat i.val e.stamp)).age.val ≤ 2*j.s.Q then 1 else 0,
    j.s.plan.R*j.s.Q/2 + linkPrice*(2*j.s.Q)⟩

def rankAt (i : Fin j.s.Q) : ℕ :=
  age j.r j.h (e.point (e.optionAt i)) (e.optionAt i).turns

theorem maximumRank : ∃ i : Fin j.s.Q, ∀ t : Fin j.s.Q, e.rankAt t ≤ e.rankAt i := by
  have pos : 0 < j.s.Q := by have := (stages j.s).1; omega
  obtain ⟨i,_,f⟩ := Finset.exists_max_image Finset.univ e.rankAt
    ⟨⟨0,pos⟩,Finset.mem_univ _⟩
  exact ⟨i,fun t => f t (Finset.mem_univ t)⟩

/-- A member selected by clock readings on the last row alone. -/
def crown : WatchSeat j.s := e.optionAt e.maximumRank.choose

theorem crown_turn : j.nearTurn (e.point e.crown) e.crown.turns := by
  change j.nearTurn (e.seat _ e.stamp) (if _ then 1 else 0)
  split
  · exact Or.inr ⟨rfl,by assumption⟩
  · exact Or.inl rfl

theorem crown_cap : e.crown.cap = j.s.plan.R*j.s.Q/2 + linkPrice*(2*j.s.Q) := rfl

theorem crown_latest (w : WatchSeat j.s) (h : j.nearTurn (e.point w) w.turns) :
    age j.r j.h (e.point w) w.turns ≤ age j.r j.h (e.point e.crown) e.crown.turns := by
  refine le_trans ?_ (e.maximumRank.choose_spec w.index)
  change age j.r j.h (e.point w) w.turns ≤
    age j.r j.h (e.point w) (if (headAt j.r j.h (e.point w)).age.val ≤ 2*j.s.Q then 1 else 0)
  unfold age
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_right
  rcases h with h | ⟨h,h'⟩
  · rw [h]; exact Nat.zero_le _
  simp [h,h']

theorem rowBound (w : WatchSeat j.s) : radius j.r j.h (e.point w) ≤ 2*j.s.Q := by
  unfold radius point
  rw [(e.last_seat w.index).2]
  change ((w.index.val:ℤ) - center j.s).natAbs ≤ 2*j.s.Q
  unfold center
  have := w.index.isLt
  omega

/-- Changing the endpoint does not advance time or lose age.
Charge the worst-case change in radial distance explicitly. -/
theorem crown_extend (w : WatchSeat j.s) (h : j.nearTurn (e.point w) w.turns)
    (c : 2*w.cap ≤ j.s.plan.R*j.s.Q) (a : Delay j.r j.h e.u (e.point w) w.turns w.cap) :
    Delay j.r j.h e.u (e.point e.crown) e.crown.turns e.crown.cap := by
  have q := e.crown_latest w h
  have b := e.rowBound w
  rw [show e.crown.cap = w.cap + (j.s.plan.R*j.s.Q/2-w.cap + p₁*0 + linkPrice*(2*j.s.Q)) by
    rw [e.crown_cap,Nat.mul_zero];omega]
  exact a.rough _ 0 _ le_rfl le_self_add (by omega) (b.trans (Nat.le_add_left _ _))

end Stage.Pending
end
end Gacs.Paper.Frontier
