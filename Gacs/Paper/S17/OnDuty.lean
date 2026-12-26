module

public import Gacs.Paper.S17.LiveClocks

/-! 17.2 → Rivets and ordinary window. The same on-duty clocks cover the old and the granted edges. The entire paid tail fits inside a single grant-clear interval. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground atCell)
open Gap15 (Protocol ClearClock near loadAt)
variable {s : Level} {S D : Type} {A : Scene s S D} {x y : ℤ} {Y : Set ℤ} {j : Bool}
    {a b u v d t : Time} {f : Gap15.Fields A} {q n : ℕ} {w : Purging A}
variable {o : ℤ} {rim : Rims s} {i : ℕ}

/-- The one while-live writer condition yields both sets of logs needed
in the final joint argument, including grants from either direction. -/
theorem OldRow.rivets {pulse : S → Bool} (h : OldRow A o rim a)
    (r : RepairInterval A (rimSpace A o) a t) (p : Protocol f)
    (clocks : liveClocks A pulse o a t)
    (stay : Retained A o a d) (ad : a ≤ d) (dt : d ≤ t) (bd : b ≤ d) :
    Rivets A pulse o rim a b d := by
  constructor
  · intro i iq h₀
    have l₀ : i < s.Q := by omega
    exact clocks _ iq _ _ le_rfl dt
      (r.initial ⟨i,l₀,rfl⟩ ((h.visible _ l₀).mpr (by omega)) ad dt)
      (r.initial ⟨i+1,iq,rfl⟩ ((h.visible _ iq).mpr (by omega)) ad dt)
      (h.links i iq h₀)
  intro i iq u ub offers
  rcases offers with left|right
  · obtain ⟨au,l,w₀,link⟩ := r.receiving p stay dt ⟨i,by omega,rfl⟩ (ub.trans bd) left
    unfold Gap15.neighborsAt at link
    rw [forward_site] at w₀ link
    exact clocks _ iq _ _ au dt l w₀ link
  obtain ⟨au,w₀,l,link⟩ := r.receiving p stay dt ⟨i+1,iq,rfl⟩ (ub.trans bd) right
  unfold Gap15.neighborsAt at link
  rw [prior_site] at l link
  exact clocks _ iq _ _ au dt l w₀ (Thirteen.swap _ _ _ link)

/-- One sweep, its seam interval, and a complete 43-level loss traceback
cost at most 105,678 upper periods after the old row was taken. -/
theorem tail_budget (A : Scene s S D) (v : Time) (rim : Rims s) :
    sewnAt A v rim + 11438*A.M.P.upper ≤ purged A v + 105678*A.M.P.upper := by
  have n : (rim.length:Time) ≤ 42 := by
    have h : rim.length ≤ 42 := rim.ends
    exact_mod_cast h
  calc
    _ = purged A v + ((rim.length:Time)*2174+2772+160+11438)*A.M.P.upper := by
      unfold sewnAt rounds
      ring
    _ ≤ _ := by
      apply add_le_add_right
      apply mul_le_mul_of_nonneg_right _ zero_le
      exact (add_le_add_left (add_le_add_left (add_le_add_left
        (mul_le_mul_of_nonneg_right n (show (0:Time) ≤ 2174 from zero_le)) 2772) 160)
        11438).trans (by norm_num)

/-- At the amplifier's physical clock ratio the whole tail fits before
the first possible delayed reset of a fresh grant. -/
theorem tail_before (A : Scene s S D) (v : Time) (rim : Rims s)
    (q₀ : 211356 < q) (ratio : A.M.P.upper ≤ 2*A.M.P.lower) :
    sewnAt A v rim + 11438*A.M.P.upper < purged A v + (q:Time)*A.M.P.lower := by
  refine (tail_budget A v rim).trans_lt (add_lt_add_right ?_ _)
  calc
    _ ≤ 105678*(2*A.M.P.lower) := mul_le_mul_of_nonneg_left ratio zero_le
    _ = 211356*A.M.P.lower := by ring
    _ < _ := mul_lt_mul_of_pos_right (by exact_mod_cast q₀) A.M.P.pos

end
end Gacs.Paper.Seventeen
