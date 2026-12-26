module

public import Gacs.Paper.S17.NextLeader
public import Gacs.Paper.S17.RowTarget

/-! G → 16.1–3. A residue walk to the disputed pitch, including actual dates before a surviving conversion to membership. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Gap15.Fields A}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ}

/-- Actual occupied columns are described by the within-
colony index before and after a potential change of kind. -/
def residue (A : Scene s S D) (x : ℤ) (t : Time) :=
  index (atCell A ⟨x,t⟩).toHead

structure Approach (A : Scene s S D) (o x y : ℤ) (t : Time) (j : Bool) (n : ℕ) : Prop where
  base : x-residue A x t*s.B = o
  reach : y = x+((n:ℤ)*sign j)*s.B
  inner : innerAddr s (residue A x t+(n:ℤ)*sign j)

variable {j : Bool}

/-- Physical distance to the contested point from either side. -/
theorem Approach.dist (r : Approach A o x y t j i) : |x-y| = (i:ℤ)*s.B := by
  rw [r.reach]
  cases j <;> simp [sign]

/-- Start the directed walk at the actual, possibly nonmember
residue. Each step consumes one of the available pitches. -/
theorem approach (base : Twelve.colony x (atCell A ⟨x,t⟩).toHead = o)
    (dest : i < s.Q) (bound : |x-Nineteen.place s o i| ≤ (q:ℤ)*s.B) :
    ∃ n ≤ q, ∃ j, Approach A o x (Nineteen.place s o i) t j n := by
  obtain ⟨n,j,e⟩ := Frontier.signed_reach (residue A x t) i
  have goto : Nineteen.place s o i = x+((n:ℤ)*sign j)*s.B := by
    have b : x-residue A x t*s.B = o := base
    unfold Nineteen.place
    rw [←e,←b]
    ring
  have f : Approach A o x (Nineteen.place s o i) t j n :=
    ⟨base,goto,by rw [e]; unfold innerAddr; omega⟩
  rw [f.dist] at bound
  have B : (0:ℤ) < s.B := by exact_mod_cast (limits s).2.1
  exact ⟨n,by exact_mod_cast le_of_mul_le_mul_right bound B,j,f⟩

/-- A remaining nonzero step always points inside the
present colony, even on an outer growth letter. -/
theorem Approach.internal (r : Approach A o x y t j (i+1)) :
    ¬endCell j (atCell A ⟨x,t⟩).toHead := by
  have e := (located x (atCell A ⟨x,t⟩).toHead).1
  have k := r.inner
  unfold residue at k
  cases j <;> simp [endCell,endAddr,innerAddr,sign] at k e ⊢ <;> omega

/-- The physical survivor read moves the inspection one
position nearer even across a fresh change of period. -/
theorem Approach.next (r : Approach A o x y t j (i+1)) (w : A.M.B = s.B)
    (step : residue A (Gap15.near A x j) v = residue A x t+sign j) :
    Approach A o (Gap15.near A x j) y v j i := by
  have e : Gap15.near A x j = x+sign j*s.B := by
    unfold Gap15.near
    rw [w,←site_eq]
    rfl
  refine ⟨?_,?_,?_⟩
  · rw [step,e,←r.base]
    ring
  · rw [r.reach,e,Nat.cast_succ]
    ring
  have g := r.inner
  rw [Nat.cast_succ,add_comm (i:ℤ)] at g
  rw [step,add_assoc,←one_add_mul]
  exact g

end
end Gacs.Paper.Seventeen.Locus
