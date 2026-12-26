module

public import Gacs.Paper.S15.Bottom

/-! For the skirting band use only a
single undamaged column to propagate the
direction of a stored wish. At the bottom,
letters of damaged neighbors still give an
existentially legal input, as in 10.16(c). -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)

def cleanStep :=
  ∀ i n, intact A i n → intact A i (n+1) →
    Ten.allowed A.M.L A.M.Tr (A.h i n) (A.h i ↑(n+1))

/-- The bottom history satisfies the
two-site-in-time local legality check without
any hypothesis on adjacent sites. -/
theorem bottom_step {q : ℕ} {ε : ℝ} {Tr : Seven.MarkedRule q} (m : Seven.timeMark Tr)
    (p : 0 ≤ ε) (u : 4*ε ≤ 1/2) (w : Seven.Paths (q+1))
    (F : Ten.Base q → Actor s) (C : Ten.Input (Actor s) → Bool → Kind → Prop) :
    cleanStep (groundFloor m p u w F C) := by
  intro x n k l
  have b := (intact_date m p u w F C x n).mp k
  have f := (intact_date m p u w F C x _).mp l
  have d := not_ne_iff.mp ((Ten.row_bad Tr w n x).not.mp f)
  refine ⟨Ten.intended w n x,?_,⟨Bool.false_ne_true,fun _ => Bool.false_ne_true⟩,?_⟩
  · change (w n x,false) = Ten.mark Tr w x n
    rw [Ten.mark,hold,Nat.floor_natCast]
    exact Prod.ext (Ten.keep ..).symm (Bool.eq_false_iff.mpr b).symm
  change (Ten.base q).det (Ten.mark Tr w x ↑(n+1)) = Ten.baseTr Tr (Ten.intended w n x)
  rw [Ten.mark,hold,Nat.floor_natCast]
  exact Prod.ext (by rw [Ten.Alphabet.det]; change Seven.Det (Ten.rows Tr w (n+1) x).1 = _
                     rw [Ten.keep]; exact d) (Bool.eq_false_iff.mpr f)

/-- A single clear column suffices for
all wish-direction checks above a clean
initialization, even beside a damaged site. -/
theorem authored_column (v : cleanStep A) (z : wishWrites A)
    {x : ℤ} {a n : ℕ} (d : a ≤ n)
    (h : ∀ t, a ≤ t → t ≤ n → intact A x t) (k : authored A x a) :
    authored A x n := by
  induction n with
  | zero =>
    have e : a = 0 := by omega
    rwa [e] at k
  | succ n ih =>
    rcases lt_or_eq_of_le d with e|e
    · have l : a ≤ n := by omega
      have o := ih l (fun t f i => h t f (by omega))
      obtain ⟨u,r,p⟩ := v x n (h n l (by omega)) (h _ d le_rfl)
      intro g j b
      rcases z _ _ p g with c|c
      · exact False.elim (c j b)
      rw [r] at c
      exact stays_directed o c g j b
    rwa [e] at k

def band (x : ℤ) (a n : ℕ) :=
  (∀ y, |y-x| ≤ 2 → authored A y a) ∧
  ∀ t : ℕ, a ≤ t → t ≤ n → ¬Ten.affects A.M.L A.M.B A.h x t true

/-- The original via-neighbor region I₁
covers the candidate start, its first donor
and every possible second donor. -/
theorem in_band {x y : ℤ} {a n t : ℕ} (g : Grid A) (h : band A x a n)
    (b : |y-x| ≤ 2) (l : a ≤ t) (k : t ≤ n) : intact A y t := by
  intro f
  apply h.2 t l k
  refine ⟨y,?_,f⟩
  rw [Ten.in_I,g.width]
  rw [abs_le] at b
  simp only [ite_true,Nat.cast_one]
  omega

end
end Gacs.Paper.Fifteen
