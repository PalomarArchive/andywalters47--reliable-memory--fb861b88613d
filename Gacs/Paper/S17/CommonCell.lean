module

public import Gacs.Paper.S17.SharedDamage

/-! G → F. Overlap under the direct work guard requires only two actual conflicting lower bodies. Both have protected margins even when only their last pitch overlaps. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

/-- The relevant part of a covered domain at one lower site.
An extension is sufficient, provided its actual residue agrees. -/
def atIndex (r : Reader s L U) (h : History ℤ L.S) (x : ℤ) (i : ℕ) (t : Time) :=
  let p := h (Nineteen.place s x i) t
  L.L.present p ∧ index (r.state p).toHead = (i:ℤ)

/-- Two bodies with different origin residues cannot coexist
in one lower row at coordinates less than a pitch apart. -/
theorem clash {i j : ℕ} (d : Regular L.L.vacancy s.B h) (diff : x ≠ y)
    (near : |Nineteen.place s x i-Nineteen.place s y j| < (s.B:ℤ))
    (g : atIndex r h x i t) (k : atIndex r h y j t) : False := by
  rw [abs_lt] at near
  obtain ⟨a,c⟩ := g
  obtain ⟨b,f⟩ := k
  rcases lt_trichotomy (Nineteen.place s x i) (Nineteen.place s y j) with e|e|e
  · have := d.legal t _ _ a b e
    omega
  · rw [e] at c
    have hj : i = j := by omega
    subst j
    unfold Nineteen.place at e
    exact diff (add_right_cancel e)
  have := d.legal t _ _ b a e
  omega

/-- Pick a genuine conflicting pair of sites in overlapping
upper bodies. One is the start of the body farther right. -/
theorem crossing_pair (diff : x ≠ y) (touch : |y-x| < (s.next.B:ℤ)) :
    ∃ i < s.Q, ∃ j < s.Q,
      |Nineteen.place s x i-Nineteen.place s y j| < (s.B:ℤ) := by
  rw [abs_lt,(limits s).1,Nat.cast_mul] at touch
  have h := (limits s).2.1
  have q := (stages s).1
  rcases diff.lt_or_gt with b|b
  · obtain ⟨i,d,m,n⟩ := SelfOrg.locate (X:=s.Q) h b.le
      (show _ < x+(s.Q:ℤ)*s.B by omega)
    exact ⟨i,d,0,by omega,by simp only [Nineteen.place,Nat.cast_zero,zero_mul,add_zero]; rw [abs_lt]; omega⟩
  obtain ⟨j,d,m,n⟩ := SelfOrg.locate (X:=s.Q) h b.le
    (show _ < y+(s.Q:ℤ)*s.B by omega)
  exact ⟨0,by omega,j,d,by simp only [Nineteen.place,Nat.cast_zero,zero_mul,add_zero]; rw [abs_lt]; omega⟩

/-- At either of the two conflicting lower positions, a strip
of nine hundredths of the whole colony to either side stays
inside the direct test about the given origin. -/
theorem protected_pitch {i : ℕ} (on : i < s.Q)
    (short : |Nineteen.place s x i-y| < (s.B:ℤ))
    (inward : 100*|z-y| ≤ 9*(s.next.B:ℤ)) : z ∈ Ten.I s.next.B x false := by
  have e : 210*s.B ≤ s.Q*s.B := Nat.mul_le_mul_right _ (stages s).1
  have k : (210:ℤ)*s.B ≤ (s.next.B:ℤ) := by rw [(limits s).1]; exact_mod_cast e
  have d := (limits s).2.1
  have out : (i:ℤ)*s.B < (s.next.B:ℤ) := by
    rw [(limits s).1,Nat.cast_mul]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast on) (by exact_mod_cast d)
  have nonneg : 0 ≤ (i:ℤ)*s.B := by positivity
  rw [abs_lt,Nineteen.place] at short
  rw [Ten.in_I]
  simp only [Bool.false_eq_true,ite_false]
  have := le_abs_self (z-y)
  have := neg_le_abs (z-y)
  omega

end
end Gacs.Paper.Frontier
