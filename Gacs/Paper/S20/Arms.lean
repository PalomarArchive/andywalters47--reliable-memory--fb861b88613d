module

public import Gacs.Paper.S20.Draw
public import Gacs.Paper.Amplifier.Reduction

/-! Consumer F, 20.6 to 21.8. Start from
a lower run of adjacent cells, or two
such runs meeting across less than one
body of empty space. The meeting date
can precede the upper observation by
one full work period. -/

@[expose] public section

namespace Gacs.Paper.Twenty

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen
open scoped Classical ENNReal
noncomputable section

variable {b : Bottom} (q : Scheme b) (w : Sample b)
    (n : ℕ) (x : ℤ) (a : ℕ) (t : Time)

def live (y : ℤ) :=
  (layer (scheme q) n).L.present (hist (scheme q) n w y t)

inductive Adjacent : ℤ → ℤ → Prop
  | first {y : ℤ} (p : live q w n t y) : Adjacent y y
  | step {y z : ℤ} (k : Adjacent y z) (g : live q w n t (z+B b.plan.R n)) :
    Adjacent y (z+B b.plan.R n)

def join (l r : ℤ) :=
  ∃ i j, Adjacent q w n t l i ∧ Adjacent q w n t j r ∧
    i ≤ j ∧ j-i < 2*(B b.plan.R n:ℤ)

def arrival (r : Time) :=
  ∃ t l e, t ≤ r+upper b.plan.R (n+1) ∧ r ≤ t+upper b.plan.R (n+1) ∧
    l ≤ SelfOrg.centered b.plan n x ∧
    SelfOrg.centered b.plan n x+(B b.plan.R (n+1):ℤ) ≤ e+B b.plan.R n ∧
    join q w n t l e

/-- Translate a lower occupied letter
directly into the observation of E. -/
theorem displayed {y : ℤ} (p : live q w n t y) :
    see (shown (scheme q)) n w y t =
      some ((layer (scheme q) n).display (hist (scheme q) n w y t)) := by
  rw [see_hist,Layer.paint]
  exact ite_eq_left p

/-- Both endpoints of an adjacent run
are occupied and in spatial order. -/
theorem endpoints {l r : ℤ} (k : Adjacent q w n t l r) :
    live q w n t l ∧ live q w n t r ∧ l ≤ r := by
  induction k with
  | first p => exact ⟨p,p,le_rfl⟩
  | step _ p h => exact ⟨h.1,p,by obtain ⟨_,_,e⟩ := h; omega⟩

/-- A run covering the point supplies a
pair of occupied positions around it. -/
theorem along {l r : ℤ} (k : Adjacent q w n t l r) (e : l ≤ x) (f : x ≤ r) :
    meeting (scheme q) w n x t := by
  have z := (scales_pos b.plan.large n).1
  induction k with
  | first p => exact ⟨_,_,_,_,e,f,by omega,displayed q w n t p,displayed q w n t p⟩
  | @step j u g ih =>
    by_cases y : x ≤ j
    · exact ih y
    exact ⟨j,_,_,_,by omega,f,by omega,displayed q w n t (endpoints q w n t u).2.1,
      displayed q w n t g⟩

/-- Whether the point lies in the first
run, the second or the gap, the lower
bracketing required by E is obtained. -/
theorem meeting_of_join {l r : ℤ} (k : join q w n t l r) (e : l ≤ x) (f : x ≤ r) :
    meeting (scheme q) w n x t := by
  obtain ⟨i,j,b₀,b₁,_,d⟩ := k
  by_cases y : x ≤ i
  · exact along q w n x t b₀ e y
  by_cases z : j ≤ x
  · exact along q w n x t b₁ z f
  exact ⟨i,j,_,_,by omega,by omega,d,displayed q w n t (endpoints q w n t b₀).2.1,
    displayed q w n t (endpoints q w n t b₁).1⟩

/-- The centered tile reaches the
observation point, and the whole work
period containing a recent upper contact
lies within the charged dates. -/
theorem arm_crossing {r : Time} (g : recent b.plan (n+1) a r) (p : arrival q w n x r) :
    crossed (scheme q) w n x a := by
  obtain ⟨v,i,j,d,z,l,k,e⟩ := p
  have m : 23*B b.plan.R n ≤ B b.plan.R (n+1) := (Eleven.step b.plan.large n).bigW
  refine ⟨v,by rw [due,Nat.cast_add]; exact d.trans (add_le_add_left g.1 _),?_,?_⟩
  · unfold roomBefore
    have f := g.2
    rw [← NNReal.coe_lt_coe] at f
    rw [← NNReal.coe_le_coe] at z ⊢
    norm_num [p₀] at f z ⊢
    linarith
  unfold SelfOrg.centered at l k
  exact meeting_of_join q w n x v e (by omega) (by omega)

end
end Gacs.Paper.Twenty
