module

public import Gacs.Paper.Gap15.EarlierSlice

/-! G → F. Distinct origins cannot both have a terminal member at conflicting pitches with the tested histories. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {i k : ℕ}

open Gap15
variable {o o' : ℤ} {dir dir' : Bool}

/-- Two arbitrary terminal dates after a clean common prefix
force simultaneous membership within that prefix. The excluded
sets need not be measurable. -/
theorem crowded {S D : Type} {A : Scene s S D}
    (p : sliceBound A) (left : Slices A o y dir u a) (right : Slices A o' z dir' u b)
    (one : belonging A o y a) (two : belonging A o' z b)
    (order : a ≤ b) (room : u+11000000000*s.high ≤ a) :
    ∃ t, u < t ∧ t ≤ u+7000000000*s.high ∧ belonging A o y t ∧ belonging A o' z t := by
  have pay := left.paid_prefix p one room
  have debit := right.paid_prefix p two (room.trans order)
  let v := u+7000000000*s.high
  have pos : 0 < (s.high:ℝ) := NNReal.coe_pos.mpr ((limits s).2.2.1.trans_le (limits s).2.2.2.1)
  have bound : ENNReal.ofReal (3200000000*(s.high:ℝ)) + ENNReal.ofReal (3200000000*(s.high:ℝ)) <
      volume (Set.Ioc (u:ℝ) (v:ℝ)) := by
    unfold v
    rw [Real.volume_Ioc,←ENNReal.ofReal_add (by positivity) (by positivity),
      NNReal.coe_add,NNReal.coe_mul,NNReal.coe_ofNat,add_sub_cancel_left]
    apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr
    linarith
  by_contra no
  have sub : Set.Ioc (u:ℝ) (v:ℝ) ⊆ misses A o y u v ∪ misses A o' z u v := by
    intro w m
    by_cases h : belonging A o y w.toNNReal
    · have n : 0 ≤ w := (NNReal.coe_nonneg _).trans m.1.le
      refine Or.inr ⟨m,fun g => no ⟨w.toNNReal,?_,?_,h,g⟩⟩
      · exact NNReal.coe_lt_coe.mp (by rw [Real.coe_toNNReal _ n];exact m.1)
      exact NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal _ n];exact m.2)
    exact .inl ⟨m,h⟩
  exact bound.not_ge ((measure_mono sub).trans
    ((measure_union_le _ _).trans (add_le_add pay debit)))

namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d)

/-- Physical vacancy legality and the unique stored address
at a site rule out this simultaneous observation. -/
theorem exclusive (diff : o ≠ o') (near : |y-z| < (j.s.B:ℤ))
    (one : belonging j.A o y t) (two : belonging j.A o' z t) : False := by
  have live {x w} (m : belonging j.A w x t) : j.L.L.present (j.h x t) := by
    apply (j.ground.letters _ ?_).1
    change (atCell j.A ⟨x,t⟩).kind.live
    rw [m.2]
    trivial
  have k := j.ok.1.1.legal t
  rw [abs_lt] at near
  rcases lt_trichotomy y z with e|e|e
  · have bad : y+(j.s.B:ℤ) ≤ z := k y z (live one) (live two) e
    omega
  · subst z
    exact diff (one.1.symm.trans two.1)
  have bad : z+(j.s.B:ℤ) ≤ y := k z y (live two) (live one) e
  omega

theorem no_pair (g : sliceBound j.A)
    (left : Slices j.A o y dir u a) (right : Slices j.A o' z dir' u b)
    (one : belonging j.A o y a) (two : belonging j.A o' z b)
    (diff : o ≠ o') (near : |y-z| < (j.s.B:ℤ))
    (order : a ≤ b) (room : u+11000000000*j.s.high ≤ a) : False := by
  obtain ⟨_,_,_,m,n⟩ := crowded g left right one two order room
  exact j.exclusive diff near m n

end Stage

end
end Gacs.Paper.Frontier
