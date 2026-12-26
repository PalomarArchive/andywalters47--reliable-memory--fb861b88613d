module

public import Gacs.Paper.Uniform.BootTrace

/-! I → 19.5. The low digit of the physical quotient is now
the requested bit of the actual startup number. Extra visits
after the last division cannot alter it. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template.Boot.Sequence
open Nine Twelve Frontier
open scoped Classical
noncomputable section

variable {α : Type} [Fintype α] {a : Table.Program α} {r : Higher}
  {x : Sample} (w : Sequence a r x)
  (size : 1 + P (actual a r) + N (actual a r) < x.s.Q)
  (addr : ordinal x < x.s.Q)
include w size addr

private theorem launch :
    current α (w.sample 2) = N (actual a r) ∧ remaining α (w.sample 2) = atDigit x := by
  have p := w.paid
  have t : 1 < w.endAt := by omega
  have u : stated (w.sample 1) = N (actual a r) := (w.sizes 0 (by omega) size).1
  have m : atDigit (w.sample 1) = atDigit x := by unfold atDigit; rw [w.address 1 t]
  have l : x.s.Q ≤ base (w.sample 1) := by
    have z := capacity (w.sample 1)
    rw [w.level 1 t] at z
    exact z
  have d : atDigit x < x.s.Q := by unfold atDigit; omega
  obtain ⟨g,h⟩ := w.previous 1 t
  have k := begin_shift a r _ g (w.clean _ t) (w.survived _ t) (w.active _ t).1
    (wide α _ (w.room _ t)).2 w.prep (by omega) (m.trans_lt (d.trans_le l))
  unfold actual at h
  rw [← h,u,m] at k
  exact k

theorem shift (t : ℕ) (h : 2 ≤ t) (e : t ≤ w.endAt) :
    current α (w.sample t) = N (actual a r) / 2 ^ min (t-2) (atDigit x) ∧
    remaining α (w.sample t) = atDigit x - (t-2) := by
  induction t, h using Nat.le_induction with
  | base => simpa using w.launch size addr
  | succ t h ih =>
    obtain ⟨g,u⟩ := w.previous t e
    have k := count_down a r _ g (w.clean _ e) (w.survived _ e) (w.active _ e).1
      (wide α _ (w.room _ e)).2 (w.later _ h e)
    obtain ⟨b,l⟩ := ih (by omega)
    unfold actual at u
    rw [← u,l,b] at k
    constructor
    · rw [k.1]
      split
      · rw [show min (t+1-2) (atDigit x) = min (t-2) (atDigit x) by omega]
      rw [show min (t+1-2) (atDigit x) = min (t-2) (atDigit x) + 1 by omega,
        pow_succ,Nat.div_div_eq_div_mul]
    exact k.2.trans (by omega)

theorem digit :
    current α x = N (actual a r) / 2 ^ atDigit x := by
  have p := w.paid
  have h := (w.shift size addr w.endAt (by omega) le_rfl).1
  rwa [w.reached,min_eq_right (by omega)] at h

end
end Gacs.Paper.Uniform.Template.Boot.Sequence
