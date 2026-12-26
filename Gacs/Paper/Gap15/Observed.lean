module

public import Gacs.Paper.Gap15.Recent

/-! G → 15.12. Drop the supplied switching times from the stay and revival estimates. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D}
    {a b c d : Time} {p : Fields A} {x : ℤ}

def entry (s : Level) (c d : Time) := min (c+s.high) d

/-- The edge is exposed between c and d, with at most two
upper periods omitted at each end. Recover a charged interval
from physical observations at the first settled date and at d.
A brief encounter may contain no switch at all. -/
theorem Fields.Open.stay_at (g : p.Open x c d) (_l : c ≤ d)
    (w : a ≤ b) (u : c ≤ a+2*s.high) (v : b ≤ d+2*s.high)
    (addr : ℤ) (k : ℕ) (aux : k ≤ (p.repair (A.h x (entry s c d))).healing.val) :
    ∃ r : Tip s, r.x = addr ∧ r.debt = k ∧
    ∃ y : Stay A r a b, y.site = x ∧ corresponds p r.read x (entry s c d) ∧
      corresponds p (y.reads y.ticks) x d := by
  have left : c+s.high ≤ a+3*s.high :=
    (add_le_add_left u _).trans_eq (by ring)
  by_cases h : c+s.high ≤ d
  · simp only [entry,min_eq_left h] at aux ⊢
    obtain ⟨i,m,o,_,y,f,_⟩ := g.recent le_rfl h
    obtain ⟨j,_,z,q,e,r,t⟩ := g.recent h le_rfl
    have ij := t i (o.trans h) y
    rw [f] at aux
    have right : b ≤ j+3*s.high :=
      v.trans ((add_le_add_left q _).trans_eq (by ring))
    obtain ⟨s₀,m₀,e₀,w₀,g₀,a₀,b₀⟩ := (g.trim m z).history ij y e w
      (o.trans left) right addr k aux
    refine ⟨s₀,m₀,e₀,w₀,g₀,?_,?_⟩
    · unfold corresponds; rw [f]; exact a₀
    · unfold corresponds; rw [r]; exact b₀
  have e := le_of_not_ge h
  simp only [entry,min_eq_right e] at aux ⊢
  have right : b ≤ d+3*s.high := v.trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  let i := p.read (Fields.nearby (A := A) x d)
  have first : corresponds p i x d := ⟨rfl,rfl,rfl⟩
  let tip : Tip s := ⟨addr,i,k,aux⟩
  let stay : Stay A tip a b := {
    reads := fun _ => i
    dates := fun _ => d
    ticks := 0
    top := rfl
    service := fun _ n => False.elim (Nat.not_lt_zero _ n)
    update := fun _ n => False.elim (Nat.not_lt_zero _ n)
    site := x
    letter := p.repair
    actor := p.actor
    matchesSite := fun _ _ => rfl
    period := g.high
    passed := g.test
    regular := g.regular
    steps := fun _ n => False.elim (Nat.not_lt_zero _ n)
    start := e.trans left
    finish := right
    ordered := w
  }
  exact ⟨tip,rfl,rfl,stay,rfl,first,first⟩

end
end Gacs.Paper.Gap15
