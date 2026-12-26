module

public import Gacs.Paper.Gap15.Ingress

/-! G → 15.16. Price the actual age of every continuing or recently copied germ on the same clock. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D}
    {a u t : Time} {m k : ℕ} {x y : ℤ}

/-- Only a germ can use the age allowance. The extra age is
charged to time that has already elapsed from the common start. -/
def young (A : Scene s S D) (a : Time) (k : ℕ) (x : ℤ) (t : Time) :=
  (atCell A ⟨x,t⟩).kind = .germ ∧
    ∃ i : ℕ, a+i*(s.low/4) ≤ t ∧ (ageAt A ⟨x,t⟩).val ≤ k+i

/-- The induction step is nonzero at every level. -/
theorem quarter_pos (s : Level) : 0 < s.low/4 :=
  div_pos (limits s).2.2.1 (by norm_num)

namespace young

/-- A charged age is no greater than the common horizon plus
the initial allowance. -/
theorem bound (h : young A a k x t) (d : byTime s a t m) :
    (ageAt A ⟨x,t⟩).val ≤ k+m := by
  obtain ⟨_,i,y,l⟩ := h
  have v : i ≤ m :=
    Nat.cast_le.mp ((mul_le_mul_iff_left₀ (quarter_pos s)).mp
      (le_of_add_le_add_left (y.trans d)))
  exact l.trans (Nat.add_le_add_left v _)

/-- Age and kind copied from a young source never use more
of the allowance even at a later site. -/
theorem same (h : young A a k x u) (v : u ≤ t)
    (z : (atCell A ⟨x,u⟩).kind = (atCell A ⟨y,t⟩).kind)
    (p : ageAt A ⟨x,u⟩ = ageAt A ⟨y,t⟩) : young A a k y t := by
  obtain ⟨g,j,l,r⟩ := h
  exact ⟨z.symm.trans g,j,l.trans v,by rw [←p]; exact r⟩

/-- A continuing germ can use one further age step because its
actual generating read was at least a quarter period earlier. -/
theorem step (h : young A a k x u) (d : byTime s a u m) (room : k+m < s.U-1)
    (v : u+s.low/4 ≤ t) (f : Table A) (q : producedAt A x u t)
    (j : (atCell A ⟨x,u⟩).kind.live) (l : (atCell A ⟨x,t⟩).kind.live) :
    young A a k x t := by
  obtain ⟨r,_⟩ := f.young q j l room ⟨h.1,h.bound d⟩
  have g : (atCell A ⟨x,u⟩).kind ≠ .member := by rw [h.1]; decide
  have z : (ageAt A ⟨x,t⟩).val ≤ (ageAt A ⟨x,u⟩).val+1 := f.unit (Table.vertical q j l) g
  obtain ⟨_,i,e,b⟩ := h
  refine ⟨r,i+1,?_,by omega⟩
  rw [Nat.cast_succ,add_mul,one_mul,←add_assoc]
  exact (add_le_add_left e _).trans v

end young

end
end Gacs.Paper.Gap15
