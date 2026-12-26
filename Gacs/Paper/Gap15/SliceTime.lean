module

public import Gacs.Paper.S17.RimTests

/-! G → F. A real member date before either observation from the price of missing a pitch. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {o o' y z : ℤ} {r r' : Bool}
    {a b t u v : Time} {i k : ℕ}

/-- Column tests for every short subinterval. Each use of
the local estimate is inside the same lower history. -/
def Slices (A : Scene s S D) (o y : ℤ) (r : Bool) (u b : Time) :=
  ∀ {a t}, u ≤ a → a ≤ t → t ≤ b → t ≤ a+11000000000*s.high → RimTests A o y r a t

theorem Slices.prefix (h : Slices A o y r u b) (l : v ≤ b) :
    Slices A o y r u v := fun f g k => h f g (k.trans l)

/-- A tariff smaller than a given initial interval forces a
real observation there. This uses only outer measure. -/
theorem member_date (paid : volume (misses A o y a b) ≤ ENNReal.ofReal ((k:ℝ)*s.high))
    (cost : k < i) (room : a+(i:Time)*s.high ≤ b) :
    ∃ t, a < t ∧ t ≤ a+(i:Time)*s.high ∧ belonging A o y t := by
  by_contra no
  have end₀ := NNReal.coe_le_coe.mpr room
  have sub : Set.Ioc (a:ℝ) ((a+(i:Time)*s.high:Time):ℝ) ⊆ misses A o y a b := by
    rintro w ⟨l,h⟩
    have p : 0 ≤ w := (NNReal.coe_nonneg _).trans l.le
    refine ⟨⟨l,h.trans end₀⟩, fun x => no ⟨w.toNNReal,?_,?_,x⟩⟩
    · exact NNReal.coe_lt_coe.mp (by rwa [Real.coe_toNNReal _ p])
    exact NNReal.coe_le_coe.mp (by rwa [Real.coe_toNNReal _ p])
  have bound := (measure_mono sub).trans paid
  rw [Real.volume_Ioc,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_natCast,add_sub_cancel_left] at bound
  have pos : 0 < (s.high:ℝ) := NNReal.coe_pos.mpr ((limits s).2.2.1.trans_le (limits s).2.2.2.1)
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr
    (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr cost) pos) |>.not_ge bound

/-- A terminal member observation buys the smaller tariff. -/
theorem Slices.cost (h : Slices A o y r u b) (p : sliceBound A)
    (seen : belonging A o y b) (d : u ≤ a) (l : a ≤ b) (w : b ≤ a+11000000000*s.high) :
    volume (misses A o y a b) ≤ ENNReal.ofReal (3200000000*(s.high:ℝ)) := by
  have end₀ : belonging A o ((ray s y r).place 0) b := by simpa [ray] using seen
  have price := p (h d l le_rfl w) (Nat.zero_le 32) end₀
  simpa only [tariff,ite_true,Nat.cast_ofNat] using price

theorem Slices.start (h : Slices A o y r u b) (p : sliceBound A)
    (seen : belonging A o y b) (d : u ≤ a)
    (l : a+4000000000*s.high ≤ b) (w : b ≤ a+11000000000*s.high) :
    ∃ t, a < t ∧ t ≤ a+4000000000*s.high ∧ belonging A o y t := by
  have charge := h.cost p seen d (le_self_add.trans l) w
  exact member_date (k:=3200000000) (i:=4000000000) (by simpa using charge)
    (by decide) (by simpa)

end
end Gacs.Paper.Seventeen.Locus
