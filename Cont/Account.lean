module

public import Cont.Record

/-! The account of a side is never far below its true size. So when a tracked gap closes, another gap can be tracked
instead at a fixed cost: the number of pieces does not depend on the gap, and a closing gap has no width. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Erosion
open scoped Classical
noncomputable section

variable {Q : ℤ} {P n : ℕ} {a : Row} {s b m r i : ℤ}

/-- A chain pays for every piece of its side. -/
theorem Held.count (h : Held Q P a s b m r) : pieces a Q ≤ P := by
  rcases h.paid with ⟨_,k⟩|⟨_,k⟩
  · exact k
  have sub : starts a Q ⊆ insert m (starts a m) := by
    intro i hi
    rw [mem_starts] at hi
    obtain ⟨⟨i0,_⟩,on,op⟩ := hi
    rcases lt_trichotomy i m with l|rfl|l
    · exact Finset.mem_insert_of_mem (mem_starts.mpr ⟨⟨i0,l⟩,on,op⟩)
    · exact Finset.mem_insert_self _ _
    · by_cases ir : i ≤ r
      · exact absurd (h.chain.links (i-1) (by omega) (by omega)) op
      · exact absurd (h.chain.beyond i (by omega)) on
  have := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  unfold pieces at *
  omega

/-- **The account is at least the edge plus 44 per piece, up to 43.** -/
theorem Kept.floor (sa : Sound Q a) (h : Kept Q n a) (on : a.cell i ≠ none) :
    (top+1:ℤ)*pieces a Q+i+1 ≤ n+top := by
  obtain ⟨P,s,b,b0,_,⟨m,r,hh⟩,c⟩ := h
  have ir : i ≤ r := by by_contra q; exact on (hh.chain.beyond i (by omega))
  have rs := hh.chain.short sa b0
  have k : (pieces a Q:ℤ) ≤ P := by exact_mod_cast hh.count
  unfold top at *
  push_cast at *
  omega

end
end Gacs.Paper.SteadyBirth.Erosion
