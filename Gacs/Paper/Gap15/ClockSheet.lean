module

public import Gacs.Paper.Gap15.ClockThaw

/-! G · §16.4 → §20.2. Pay an entire interval of possible pulse activity at all sites, regardless of how many sites act at once. Charge per quarter of a lower dwell, the actual observation lag. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ}

def mesh (step : Time) (dates : Finset Time) (n : ℕ) : Finset Time :=
  (dates ×ˢ Finset.range n).image fun v => v.1+(v.2:Time)*step

theorem mesh_size (step : Time) (dates : Finset Time) (n : ℕ) :
    (mesh step dates n).card ≤ dates.card*n := by
  apply Finset.card_image_le.trans
  rw [Finset.card_product,Finset.card_range]

theorem mesh_entry {step : Time} {dates : Finset Time} (start : u ∈ dates)
    (lo : u ≤ t) (hi : t < u+(n:Time)*step) :
    ∃ q ∈ mesh step dates n, q ≤ t ∧ t < q+step := by
  have grid (n : ℕ) (h : t < u+(n:Time)*step) :
      ∃ i < n, (u+(i:Time)*step ≤ t ∧ t < u+(i:Time)*step+step) := by
    induction n with
    | zero => simp [lo.not_gt] at h
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc] at h
      rcases lt_or_ge t (u+(n:Time)*step) with first|last
      · obtain ⟨i,ile,r⟩ := ih first
        exact ⟨i,Nat.lt_succ_of_lt ile,r⟩
      exact ⟨n,Nat.lt_succ_self n,last,h⟩
  obtain ⟨i,inside,q⟩ := grid n hi
  exact ⟨_,Finset.mem_image.mpr ⟨(u,i),Finset.mem_product.mpr
    ⟨start,Finset.mem_range.mpr inside⟩,rfl⟩,q⟩

def pulseSlots (dates : Finset Time) := mesh (j.M.P.lower/4) dates 16920

theorem pulse_fit (dates : Finset Time) (size : dates.card ≤ 12*j.s.Q+1)
    (room : 400000000 ≤ j.s.plan.R) : fuel (j.pulseSlots dates) ≤ stripBudget j.s := by
  have q := (stages j.s).1
  have amount := Nat.mul_le_mul_right j.s.Q room
  have count : (j.pulseSlots dates).card ≤ dates.card *16920 := mesh_size _ _ _
  unfold fuel stripBudget
  rw [show initialFee = 135 by decide,show jumpFee = 332 by decide]
  omega

theorem pulse_slot {dates : Finset Time} (start : u ∈ dates) (lo : u ≤ t)
    (hi : t < u+2820*j.s.high) :
    ∃ q ∈ j.pulseSlots dates, q ≤ t ∧ t < q+j.M.P.lower/4 := by
  apply mesh_entry start lo
  apply hi.trans_le
  apply add_le_add_right
  have ratio : 2*j.s.high ≤ 3*j.M.P.lower := (limits j.s).2.2.2.2
  calc
    _ = 1410*(2*j.s.high) := by ring
    _ ≤ 1410*(3*j.M.P.lower) := mul_le_mul_of_nonneg_left ratio zero_le
    _ = _ := by push_cast;ring

end Stage

end
end Gacs.Paper.Frontier
