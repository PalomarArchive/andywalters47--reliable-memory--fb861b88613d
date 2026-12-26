module

public import Gacs.Paper.Gap15.SliceTime

/-! G → F. Iterate real short slices arbitrarily far back inside the common inspection band. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {o o' y z : ℤ} {r r' : Bool}
    {a b t u v : Time} {i k : ℕ}

/-- Recursively pick a fresh observation at least seven billion
upper dwells earlier. The clocks need not hit any prescribed
real date, and no independence of consecutive windows is needed. -/
theorem Slices.earlier (h : Slices A o y r u b) (p : sliceBound A)
    (seen : belonging A o y b) (d : u ≤ a)
    (room : a+4000000000*s.high ≤ b) :
    ∃ t, a < t ∧ t ≤ a+4000000000*s.high ∧ belonging A o y t := by
  have pos := (limits s).2.2.1.trans_le (limits s).2.2.2.1
  have len : 0 < 7000000000*s.high := by positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (b/(7000000000*s.high))
  have bound := (div_lt_iff₀ len).mp hk
  clear hk
  induction k generalizing b with
  | zero => rw [Nat.cast_zero,zero_mul] at bound; exact (bound.not_ge zero_le).elim
  | succ k ih =>
    by_cases done : b ≤ a+11000000000*s.high
    · exact h.start p seen d room done
    have long := lt_of_not_ge done
    let z := b-11000000000*s.high
    have ez : z+11000000000*s.high = b := tsub_add_cancel_of_le (le_add_self.trans long.le)
    have earlier : a ≤ z := le_of_add_le_add_right (long.le.trans ez.ge)
    have step : z+4000000000*s.high ≤ b :=
      (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num : (4000000000:Time) ≤ 11000000000)
        zero_le) _).trans ez.le
    obtain ⟨v,lv,rv,mem⟩ := h.start p seen (d.trans earlier) step ez.ge
    by_cases inside : v ≤ a+4000000000*s.high
    · exact ⟨v,earlier.trans_lt lv,inside,mem⟩
    have cost : v+7000000000*s.high ≤ b := by
      have bill := add_le_add_left rv (7000000000*s.high)
      rw [add_assoc,←add_mul,show (4000000000:Time)+7000000000 = 11000000000 by norm_num,ez] at bill
      exact bill
    rw [Nat.cast_succ,add_mul,one_mul] at bound
    exact ih (h.prefix (rv.trans step)) mem (le_of_not_ge inside)
      (lt_of_add_lt_add_right (cost.trans_lt bound))

/-- Both observations can be moved to the same seven-billion
prefix of an eleven-billion window, with at most 3.2 billion
units of absence in that prefix. -/
theorem Slices.paid_prefix (h : Slices A o y r u b) (p : sliceBound A)
    (seen : belonging A o y b) (room : u+11000000000*s.high ≤ b) :
    volume (misses A o y u (u+7000000000*s.high)) ≤ ENNReal.ofReal (3200000000*(s.high:ℝ)) := by
  have end₀ : u+7000000000*s.high+4000000000*s.high = u+11000000000*s.high := by ring
  obtain ⟨t,l,m,c⟩ := h.earlier p seen le_self_add (end₀.le.trans room)
  rw [end₀] at m
  have h₀ : Slices A o y r u t := h.prefix (m.trans room)
  have paid := h₀.cost p c le_rfl (le_self_add.trans l.le) m
  refine le_trans (measure_mono ?_) paid
  rintro w ⟨⟨lo,hi⟩,open₀⟩
  exact ⟨⟨lo,hi.trans (NNReal.coe_le_coe.mpr l.le)⟩,open₀⟩

end
end Gacs.Paper.Seventeen.Locus
