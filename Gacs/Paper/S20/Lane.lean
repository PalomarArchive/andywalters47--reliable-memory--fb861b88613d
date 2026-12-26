module

public import Gacs.Paper.S20.Steps
public import Gacs.Paper.Amplifier.Copy
public import Gacs.Paper.Lift21.Select

/-! Consumer F for the predictable choice
in E. Use FRESH's extension of a schedule
from admissible physical paths. There is
only one slot and a fixed site. No test
of later damage occurs in the selector. -/

@[expose] public section

namespace Gacs.Paper.Twenty

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen
open scoped Classical ENNReal
noncomputable section

open Seven (region filtration Selector)
open Lift21 (Schedule Request Slot)

variable {b : Bottom} {c : ℝ} (q : Scheme b) (m : Trial b c)
    (n : ℕ) (x : ℤ) (a : Time)

def crop : Set (Sample b) := {w | w ∈ SelfOrg.starts m ∧ reliable (scheme q) m n w ∧
  freshCore b n x a w ∧ ∃ r s, SelfOrg.guarded (scheme q) m (n+1) x a w r s}

def dated (f : Layout) (n : ℕ) (a t : Time) :=
  a+9*(upper f.R n:Time) ≤ t ∧ t ≤ a+2*upper f.R (n+1)

def ticket : Lift21.Slot 1 := (0,0)

def appeal (x : ℤ) (t : Time) : Request := (false,x,t)

def upperEnd (f : Layout) (n : ℕ) (a : Time) := a+3*(upper f.R (n+1):Time)

/-- The work patch gives room for a
fresh slot even after charging the full
two periods behind the anchor needed
to check the lower event. -/
theorem dates_fit (f : Layout) {t : Time} (e : dated f n a t) :
    1 ≤ t ∧ t+3*upper f.R n ≤ upperEnd f n a := by
  have k := (scales_pos f.large n).2.2
  have y := (Eleven.step f.large n).bigH
  have j : (1:ℝ) ≤ upper f.R n := by exact_mod_cast k
  obtain ⟨l,r⟩ := e
  unfold upperEnd
  rw [← NNReal.coe_le_coe] at l r
  rw [← NNReal.coe_le_coe,← NNReal.coe_le_coe]
  push_cast at l r ⊢
  constructor <;> linarith [NNReal.coe_nonneg a]

/-- The chosen lower expenditure is
inside the upper future support without
conditioning on a clean start. -/
theorem within_future (f : Layout) {t : Time} (e : dated f n a t) :
    region (future f n x t) ⊆ region (future f (n+1) x a) := by
  rintro z ⟨h,g,k⟩
  have w : 23*B f.R n ≤ B f.R (n+1) := (Eleven.step f.large n).bigW
  refine ⟨?_,lt_of_le_of_lt (le_self_add.trans e.1) g,k.trans (dates_fit n a f e).2⟩
  change z.1 ∈ Ten.I (B f.R n) x false at h
  change z.1 ∈ Ten.I (B f.R (n+1)) x false
  rw [Ten.in_I] at h ⊢
  simp only [Bool.false_eq_true,ite_false] at h ⊢
  omega

structure Anchor where
  sites : Finset ℤ
  when : Sample b → Time
  delay : ∀ w ∈ crop q m n x a, dated b.plan n a (when w)
  causal : ∀ w ∈ crop q m n x a, ∀ v ∈ crop q m n x a,
    Lift21.agrees sites (when w) w v → when v = when w

variable (d : Anchor q m n x a)

def lane : Schedule b n (region (future b.plan (n+1) x a)) 1 (crop q m n x a) where
  sites := d.sites
  limit := upperEnd b.plan n a
  nonzero := by
    have p := (scales_pos b.plan.large (n+1)).2.2
    have j : (1:Time) ≤ upper b.plan.R (n+1) := by exact_mod_cast p
    exact j.trans (le_add_self.trans' (le_mul_of_one_le_left zero_le (by norm_num)))
  ask w i := if i = ticket then some (appeal x (d.when w)) else none
  window w h i r e := by
    split at e
    · cases e
      exact dates_fit n a b.plan (d.delay w h)
    contradiction
  inside w h i r e := by
    split at e
    · cases e
      exact within_future n x a b.plan (d.delay w h)
    contradiction
  localChoice w h i r e v k b₀ := by
    split at e
    · rename_i i₀
      cases e
      rw [ite_eq_left i₀,d.causal w h v k b₀]
    contradiction
  apart _ _ i j k _ _ _ _ := (k (Subsingleton.elim i.1 j.1)).elim
  narrow _ _ i j k _ _ e f := by
    by_cases i₀ : i = ticket
    · rw [ite_eq_right (show j ≠ ticket from i₀ ▸ k.symm)] at f
      contradiction
    rw [ite_eq_right i₀] at e
    contradiction

end
end Gacs.Paper.Twenty
