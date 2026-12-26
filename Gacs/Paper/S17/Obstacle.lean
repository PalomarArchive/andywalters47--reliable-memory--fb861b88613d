module

public import Gacs.Paper.S17.Signal

/-! Lemma 14.7 → 17.2. Occupied obstacles need not be aligned.
After the first one leaves, a new obstruction at any base in the
strip is necessarily a physical birth. This includes simultaneous
replacement at a different base. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Ten (Rob)
variable {s : Level} {S D : Type} {M : Rob S D} {h : History ℤ S}
    {x y z : ℤ} {a v b t : Time} {j : Bool}

def strip (x : ℤ) (B : ℕ) (j : Bool) (y : ℤ) :=
  if j then x < y ∧ y < x+B else x-B < y ∧ y < x

/-- Only the strip opposite the active donor can hold an
obstruction to x. The other half overlaps that donor. -/
theorem opposite (r : Regular M.L.vacancy M.B h)
    (m : M.L.present (h (Ten.shift x (!j) M.B) b)) (g : M.L.present (h y b))
    (d : 0 < |y-x|) (l : |y-x| < M.B) : strip x M.B j y := by
  have q := r.legal b _ _ m g
  have u := r.legal b _ _ g m
  rw [abs_lt] at l
  have := abs_pos.mp d
  cases j <;> simp [strip,Ten.shift] at q u ⊢ <;> omega

/-- At any single time two bases in the same strip cannot
both be occupied unless identical. -/
theorem lone (r : Regular M.L.vacancy M.B h)
    (e : strip x M.B j y) (g : strip x M.B j z)
    (a : M.L.present (h y b)) (c : M.L.present (h z b)) : y = z := by
  have h₀ := r.legal b _ _ a c
  have k := r.legal b _ _ c a
  cases j <;> simp [strip] at e g <;> omega

/-- The competing creators lie in another single strip.
Identify their positions by translating the competing bases. -/
theorem lone_creator (r : Regular M.L.vacancy M.B h)
    (e : strip x M.B j y) (g : strip x M.B j z)
    (a : M.L.present (h (Ten.shift y j M.B) b)) (c : M.L.present (h (Ten.shift z j M.B) b)) : y = z := by
  have h₀ := r.legal b _ _ a c
  have k := r.legal b _ _ c a
  cases j <;> simp [strip,Ten.shift] at h₀ k e g <;> omega

/-- Between an observation of vacancy and one of occupation
the first occupied switch is a birth with an actual vacant
left limit. -/
theorem first_birth (r : Regular M.L.vacancy M.B h) (d : a ≤ t)
    (g : ¬M.L.present (h y a)) (m : M.L.present (h y t)) :
    ∃ b, a < b ∧ b ≤ t ∧ Ten.birth M.L h y b ∧
      ∀ u, a ≤ u → u < b → ¬M.L.present (h y u) := by
  obtain ⟨b,l,k,sw,e,z⟩ := firstExit r.right r.finite
    (P := fun q => ¬M.L.present q) d g (not_not.mpr m)
  obtain ⟨w,_,p,_⟩ := prior r.finite (zero_le.trans_lt l) sw
  obtain ⟨u,y₀,y₁⟩ := exists_between (max_lt p.1 l)
  have n := z u ((le_max_right _ _).trans y₀.le) y₁
  rw [throughout r.right p ((le_max_left _ _).trans y₀.le) y₁] at n
  exact ⟨b,l,k,⟨not_not.mp e,h y w,⟨w,p.1,fun _ i j => throughout r.right p i.le j⟩,n⟩,z⟩

/-- A different obstruction can appear at the exact switch
erasing the old one. Its birth is still no earlier than that
switch, and uses the full left-limit test. -/
theorem next_obstacle (r : Regular M.L.vacancy M.B h)
    (e : strip x M.B j y) (g : strip x M.B j z) (q : v < b) (k : b ≤ t)
    (f : ∀ u, v ≤ u → u < b → M.L.present (h y u))
    (gone : ¬M.L.present (h y b)) (m : M.L.present (h z t)) :
    ∃ u, b ≤ u ∧ u ≤ t ∧ Ten.birth M.L h z u := by
  by_cases d : y = z
  · subst z
    obtain ⟨u,i,r₀,n,_⟩ := first_birth r k gone m
    exact ⟨u,i.le,r₀,n⟩
  have r₀ : ¬M.L.present (h z v) := fun n => d (lone r e g (f _ le_rfl q) n)
  obtain ⟨u,i,k₀,n,_⟩ := first_birth r (q.le.trans k) r₀ m
  exact ⟨u,le_of_not_gt (fun w => d (lone r e g (f _ i.le w) n.1)),k₀,n⟩

/-- The target itself, or a base of the open strip. A cell of the other color at the target blocks it
like an obstruction off the grid. -/
def site (x : ℤ) (B : ℕ) (j : Bool) (y : ℤ) := y = x ∨ strip x B j y

theorem lone_site (r : Regular M.L.vacancy M.B h)
    (e : site x M.B j y) (g : site x M.B j z)
    (a : M.L.present (h y b)) (c : M.L.present (h z b)) : y = z := by
  have h₀ := r.legal b _ _ a c
  have k := r.legal b _ _ c a
  have width := M.width
  cases j <;> simp [site,strip] at e g <;> omega

theorem lone_creator_site (r : Regular M.L.vacancy M.B h)
    (e : site x M.B j y) (g : site x M.B j z)
    (a : M.L.present (h (Ten.shift y j M.B) b)) (c : M.L.present (h (Ten.shift z j M.B) b)) : y = z := by
  have h₀ := r.legal b _ _ a c
  have k := r.legal b _ _ c a
  have width := M.width
  cases j <;> simp [site,strip,Ten.shift] at h₀ k e g <;> omega

theorem next_site (r : Regular M.L.vacancy M.B h)
    (e : site x M.B j y) (g : site x M.B j z) (q : v < b) (k : b ≤ t)
    (f : ∀ u, v ≤ u → u < b → M.L.present (h y u))
    (gone : ¬M.L.present (h y b)) (m : M.L.present (h z t)) :
    ∃ u, b ≤ u ∧ u ≤ t ∧ Ten.birth M.L h z u := by
  by_cases d : y = z
  · subst z
    obtain ⟨u,i,r₀,n,_⟩ := first_birth r k gone m
    exact ⟨u,i.le,r₀,n⟩
  have r₀ : ¬M.L.present (h z v) := fun n => d (lone_site r e g (f _ le_rfl q) n)
  obtain ⟨u,i,k₀,n,_⟩ := first_birth r (q.le.trans k) r₀ m
  exact ⟨u,le_of_not_gt (fun w => d (lone_site r e g (f _ i.le w) n.1)),k₀,n⟩

end
end Gacs.Paper.Seventeen
