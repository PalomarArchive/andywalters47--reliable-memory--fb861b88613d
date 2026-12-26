module

public import Gacs.Paper.S15.Pillar

/-! A backward change of site due to
an actual nongerm or germ parent. The
first and second moves in p.149 have
separate source and destination letters. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)
    {x y z : ℤ} {a b m n : ℕ} {ps qs : List Event}

def transfer (i : ℤ) (t : ℕ) (j : ℤ) :=
  |i-j| = 1 ∧ ¬liveAt A j t ∧ rowStep A (tick i t) (tick j (t+1)) ∧
    (parental A (tick i t) (tick j (t+1)) ∨ germStep A (tick i t) (tick j (t+1)))

/-- A step into an old nonlive site
must be parental and have displacement
one. A vertical link would have required
a live state at that site. -/
theorem actual_transfer (g : Grid A) (d : ¬liveAt A y b)
    (k : rowStep A (tick z b) (tick y (b+1))) : transfer A z b y := by
  have e : parental A (tick z b) (tick y (b+1)) ∨ germStep A (tick z b) (tick y (b+1)) := by
    rcases k.1 with (v|v)|v
    · have l : z = y := v.1.1
      subst z
      exact False.elim (d v.1.2.2.1)
    · exact Or.inl v
    exact Or.inr v
  refine ⟨?_,d,k,e⟩
  have q : (A.M.B:ℤ) = 1 := by simp [g.width]
  rcases e with h|h
  · exact (parent_link A _ _ h).2.1.trans q
  exact (germ_data A h).2.1.trans q

/-- At the start of a run in the I₁
band, either the scan can stop or there
is a predecessor one date earlier with
the actual parent and the exact update. -/
theorem parent_in (g : Grid A) (v : cleanStep A) (r : LocalWrites A)
    (k : a ≤ m) (u : m ≤ n) (h : band A x a n) (f : |y-x| ≤ 1)
    (b : starts A y a m) (l : liveAt A y m) :
    stops A a y m ∨ ∃ t ≥ a, ∃ z, m = t+1 ∧ transfer A z t y := by
  rcases b with c|⟨t,c,e,d⟩
  · exact Or.inl (Or.inl c.symm)
  subst m
  have j : ∀ z, |z-y| ≤ 1 → |z-x| ≤ 2 := by
    intro z h
    rw [abs_le] at h f ⊢
    omega
  have i := in_band A g h (j y (by simp)) k u
  have o : soundRow A y t := fun z p => in_band A g h (j z p) e (by omega)
  have w : ∀ z, |z-y| ≤ 1 → authored A z t :=
    fun z p => authored_column A v r.requests e
      (fun _ t q => in_band A g h (j z p) t (by omega)) (h.1 _ (j z p))
  rcases back150 A g r i l o w with m|⟨z,_,_,_,step⟩
  · exact Or.inl (Or.inr m)
  exact Or.inr ⟨t,e,z,rfl,actual_transfer A g d step⟩

/-- Joining two stretches gives exactly the
sum of the lengths. -/
theorem combine (p : stretch A z a ps y b) (q : stretch A y b qs x n) :
    stretch A z a (ps++qs) x n := by
  obtain ⟨j,l,t,g⟩ := p
  obtain ⟨k,r,u,_⟩ := q
  refine ⟨join j k,?_,?_,g⟩
  · rw [List.length_append]; omega
  rw [abs_le] at t u ⊢
  rw [List.length_append]; omega

/-- A parental move by itself is a
one-step stretch with a live clean origin. -/
theorem across_one (d : transfer A z a y) :
    stretch A z a [tick y (a+1)] y (a+1) := by
  have q := d.2.2.1
  exact ⟨.step q (.nil _),by simp [Nat.add_comm],by simp [d.1],q.2.2.2.2.1,q.2.2.1⟩

end
end Gacs.Paper.Fifteen
