module

public import Gacs.Paper.S17.DryMember

/-! G → F. A deep intersection forces one younger site to lie farther inside the older footprint than the entire paid reach. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

open Seventeen.Locus
def narrowOverlap (s : Level) (x y : ℤ) :=
  (s.next.B:ℤ) ≤ |y-x| + (2*(edgeWidth s:ℤ)+1)*s.B

/-- For an overlap larger than two possible excursions and
one pitch, choose a later address protected on both sides in
the earlier body, without assuming aligned grids. -/
theorem interior_pitch (apart : x ≠ y) (deep : ¬narrowOverlap s x y) :
    ∃ i < s.Q, ∀ w,
      |w-Nineteen.place s y i| ≤ (edgeWidth s:ℤ)*s.B →
        x ≤ w ∧ w < x+s.next.B := by
  have pos : 0 < (s.B:ℤ) := by exact_mod_cast (limits s).2.1
  have q := (stages s).1
  have small : edgeWidth s + 1 < s.Q := by
    unfold edgeWidth
    rw [show healSpan = 43 by decide]
    omega
  unfold narrowOverlap at deep
  rw [(limits s).1,Nat.cast_mul,add_mul,one_mul,mul_assoc] at deep
  rw [(limits s).1,Nat.cast_mul]
  rcases apart.lt_or_gt with l|l
  · rw [abs_of_pos (sub_pos.mpr l)] at deep
    refine ⟨edgeWidth s,by omega,?_⟩
    intro w m
    rw [Nineteen.place,abs_le] at m
    omega
  rw [abs_of_neg (sub_neg.mpr l)] at deep
  refine ⟨s.Q-(edgeWidth s+1),by omega,?_⟩
  intro w m
  rw [Nineteen.place,Nat.cast_sub small.le,Nat.cast_add,Nat.cast_one,
    sub_mul,add_mul,one_mul,abs_le] at m
  omega

namespace Overlap
variable (e : Overlap r h)

/-- The direct physical strip is available at any later
address whose start lies in the earlier body. -/
theorem touched (f : Gap15.funded s) (core : e.directCore x a)
    (dry : Ten.clear L.L s.next.B s.next.high h x a false)
    {i : ℕ} (k : i < s.Q)
    (lo : e.left ≤ Nineteen.place s e.other i)
    (hi : Nineteen.place s e.other i < e.left+s.next.B) :
    deepPast s L h (Nineteen.place s e.other i) e.later := by
  rw [(limits s).1,Nat.cast_mul] at hi
  obtain ⟨j,l,h₁,h₂⟩ := SelfOrg.locate (X:=s.Q) (limits s).2.1 lo hi
  have near : |Nineteen.place s e.left j-Nineteen.place s e.other i| < (s.B:ℤ) := by
    rw [abs_lt]
    change Nineteen.place s e.left j ≤ _ at h₁
    change _ < Nineteen.place s e.left j + s.B at h₂
    have := (limits s).2.1
    omega
  exact (e.deep f core dry l k near).2

end Overlap

end
end Gacs.Paper.Frontier
