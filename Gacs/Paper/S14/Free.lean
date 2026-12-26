module

public import Gacs.Paper.S14.Born

/-! The unobstructed case fits precisely in Lemma
14.7's printed open-left rectangle for the parameters
of §12. The final three upper periods need no blocker
on the right. The left obstruction is impossible by
separation and the donor's presence. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Rob I)

variable {s : Level} {S D : Type} {M : Rob S D} {h : History ℤ S}
    {x : ℤ} {a : Time} (F : S → Actor s)

def creationClear (M : Rob S D) (h : History ℤ S) (x : ℤ) (a : Time) :=
  ∀ b, a < b → b ≤ a+tau p₀ M.P.upper+13*M.P.upper →
    ∀ y, 10*x-51*M.B ≤ 10*y → 10*y < 10*x+61*M.B → h y b ∉ M.L.bad

/-- The rectangle in 14.7(a) contains the full
computation inputs of donor and target at each
of its times. -/
theorem both_sites (c : creationClear M h x a)
    {b : Time} (v : a < b) (l : b ≤ a+36*M.P.upper)
    {y : ℤ} (p : y = x-M.B ∨ y = x) : ¬Ten.affects M.L M.B h y b true := by
  rintro ⟨z,i,d⟩
  rw [Ten.in_I] at i
  simp only [ite_true] at i
  have t : a+tau p₀ M.P.upper+13*M.P.upper = a+36*M.P.upper := by
    norm_num [tau,p₀]; ring
  exact c b v (l.trans_eq t.symm) z (by omega) (by omega) d

/-- The widened rectangle contains the tests of every base within two
bodies of the target. -/
theorem near_site (c : creationClear M h x a)
    {b : Time} (v : a < b) (l : b ≤ a+36*M.P.upper)
    {y : ℤ} (p : |y-x| ≤ 2*(M.B:ℤ)) : ¬Ten.affects M.L M.B h y b true := by
  rintro ⟨z,i,d⟩
  rw [Ten.in_I] at i
  simp only [ite_true] at i
  have t : a+tau p₀ M.P.upper+13*M.P.upper = a+36*M.P.upper := by
    norm_num [tau,p₀]; ring
  rw [abs_le] at p
  exact c b v (l.trans_eq t.symm) z (by omega) (by omega) d

/-- Occupied visible donor on the printed interval
and the exact damage hypothesis suffice for the clean
checks throughout its central 29 periods. -/
theorem center_interval (p : passed M h) (r : rightConstant h) (f : finiteSwitches h)
    (clear : creationClear M h x a)
    (source : ∀ b, a < b → b ≤ a+36*M.P.upper → seenLetter M.L (h (x-M.B) b)) :
    IntervalChecks M h (x-M.B) (a+4*M.P.upper) (a+4*M.P.upper+29*M.P.upper) := by
  have pos := M.P.pos.trans_le M.P.ordered
  refine ⟨p,r,f,?_,?_⟩
  · intro b l t
    have q : a+4*M.P.upper+29*M.P.upper ≤ a+36*M.P.upper := by
      rw [show a+4*M.P.upper+29*M.P.upper = a+33*M.P.upper by ring]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
    exact (source b ((lt_add_of_pos_right _ (by positivity)).trans_le l) (t.trans q)).1
  intro b l t
  apply cover
  intro u k d
  refine both_sites clear (lt_of_add_lt_add_right (l.trans_lt k)) ?_ (Or.inl rfl)
  exact d.trans ((add_le_add_left t _).trans_eq (by ring))

/-- With the actual 14.5 update and the stated
conditions, either x is occupied in J as claimed or a
right overlap is present between periods 28 and 33.
This is a dichotomy. The hard obstruction case remains. -/
theorem creation_or_blocker (clean : M.L.vacancy.vac ∉ M.L.bad)
    (letter : ∀ z, M.L.present z ↔ (F z).kind ≠ .vac)
    (rule : vacantRule F M) (out : issues F true M)
    (p : passed M h) (r : rightConstant h) (f : finiteSwitches h)
    (sep : ∀ b, separated M.L.vacancy M.B (atTime h b))
    (clear : creationClear M h x a)
    (source : ∀ b, a < b → b ≤ a+36*M.P.upper → seenLetter M.L (h (x-M.B) b)) :
    (∃ b, a < b ∧ b ≤ a+36*M.P.upper ∧ M.L.present (h x b)) ∨
    ∃ b, a+28*M.P.upper ≤ b ∧ b ≤ a+33*M.P.upper ∧
      ∃ y, x < y ∧ y < x+M.B ∧ M.L.present (h y b) := by
  have pos := M.P.pos.trans_le M.P.ordered
  have eq : Ten.shift (x-M.B) true M.B = x := by simp [Ten.shift]
  have dur : a+4*M.P.upper+29*M.P.upper = a+33*M.P.upper := by ring
  have start : a+4*M.P.upper+24*M.P.upper = a+28*M.P.upper := by ring
  have q : a+4*M.P.upper+29*M.P.upper ≤ a+36*M.P.upper := by
    rw [dur]; exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have low : a < a+4*M.P.upper := lt_add_of_pos_right _ (by positivity)
  have vis := fun b l t => source b (low.trans_le l) (le_trans t q)
  by_cases block : ∃ b, a+28*M.P.upper ≤ b ∧ b ≤ a+33*M.P.upper ∧
      ∃ y, x < y ∧ y < x+M.B ∧ M.L.present (h y b)
  · exact Or.inr block
  left
  have g := center_interval p r f clear source
  have claim := unobstructed F true clean letter rule out g vis
  rw [eq] at claim
  have cc : Ten.clear M.L M.B M.P.upper h x (a+4*M.P.upper+24*M.P.upper) true := by
    intro b z
    have t : a+2*M.P.upper ≤ a+4*M.P.upper+24*M.P.upper := by
      rw [start]; exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
    apply both_sites clear (lt_of_add_lt_add_right (t.trans_lt z.1)) _ (Or.inr rfl)
    refine z.2.trans ?_
    rw [show a+4*M.P.upper+24*M.P.upper+3*M.P.upper = a+31*M.P.upper by ring]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have t2 : a+2*M.P.upper ≤ a+4*M.P.upper+24*M.P.upper := by
    rw [start]; exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  obtain ⟨b,g,j,o⟩ := claim cc (by
    intro y hy b l u w z
    apply near_site clear (lt_of_add_lt_add_right ((t2.trans l).trans_lt z.1)) _ hy
    refine z.2.trans ((add_le_add_left u _).trans ?_)
    rw [show a+4*M.P.upper+24*M.P.upper+3*M.P.upper+3*M.P.upper = a+(34:Time)*M.P.upper by ring]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _) (by
    intro u i k y d e o
    have h' := (vis u (le_self_add.trans i) k).1
    have t := sep u (x-M.B) y h' o
    have z : x-M.B < y := by rw [abs_lt] at e; omega
    have r := t z
    have ne : y ≠ x := sub_ne_zero.mp (abs_pos.mp d)
    exact block ⟨u,start.ge.trans i,k.trans_eq dur,y,by omega,by rw [abs_lt] at e; omega,o⟩)
  exact ⟨b,low.trans_le g,j.trans q,o⟩

end
end Gacs.Paper.Fourteen
