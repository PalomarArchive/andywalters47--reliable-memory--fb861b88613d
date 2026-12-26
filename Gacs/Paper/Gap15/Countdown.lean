module

public import Gacs.Paper.Gap15.Marking

/-! G → 15.12. Charge exposure under the 17.2 timing requirement, preserving the original Die(p₂). -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

structure FrontRead (s : Level) where
  u : Ten.Input (Repair s)
  delay : Counter markDelay
  death : Timer p₂

variable {s : Level} (i j : FrontRead s)

def waitCost (w : Counter markDelay) := if w.val = 0 then markDelay+1 else w.val

def needed (f : Bool) (w : Counter markDelay) (y : Timer p₂) :=
  if f then Fourteen.left y else waitCost w + 2*p₂

def need := needed i.u.center.decaying i.delay i.death
def recorded := (repairControl i.u i.delay).2

/-- One paid call. It is exposed, or it sees only dying larger neighbors and leaves no mark. -/
def ticking :=
  slowMark i.u i.delay ∧ (anyExposed i.u → (decay i.u i.death).2 = some j.death) ∧
    (¬anyExposed i.u → j.u.center.decaying = false) ∧
    recorded i = (j.u.center.decaying,j.delay)

/-- With arbitrary initial register contents the cost is positive.
Even a damaged zero delay adds at most one more call. -/
theorem need_range : 1 ≤ need i ∧ need i ≤ markDelay+2*p₂+1 := by
  have h := Fourteen.range i.death (by decide)
  have e := i.delay.isLt
  unfold need needed waitCost
  split_ifs <;> omega

/-- With the extended first delay, every surviving call at an
exposed site still uses at least one of the remaining calls. -/
theorem consume (u : Ten.Input (Repair s)) (w : Counter markDelay) (y z : Timer p₂)
    (e : anyExposed u) (d : (decay u y).2 = some z) :
    needed u.center.decaying w y ≥
      needed (repairControl u w).2.1 (repairControl u w).2.2 z + 1 := by
  cases f : u.center.decaying
  · by_cases urgent : exhausted u.center
    · have mark := (slow_mark u w e).2.1.mpr (Or.inr (Or.inr urgent))
      rw [(first_flag u (loaded p₂) y e f).2] at d
      have eq : fresh p₂ = z := Option.some.inj d
      subst z
      have freshCost : Fourteen.left (fresh p₂) = 2*p₂ := by decide
      have pos : 0 < waitCost w := by unfold waitCost; split <;> omega
      simp only [needed,mark,ite_true,Bool.false_eq_true,ite_false,freshCost]
      omega
    apply le_of_eq
    symm
    have a : (repairControl u w).2.1 = true ↔ w.val = 1 := by
      rw [(slow_mark u w e).2.1,f]; simp [due,urgent]
    rw [(first_flag u (loaded p₂) y e f).2] at d
    have k := Option.some.inj d
    change fresh p₂ = z at k
    subst z
    simp only [needed,(slow_mark u w e).2.2,a]
    have t := w.isLt
    norm_num [waitCost,waitStep,Fourteen.left,fresh,loaded,p₂,p₀,healSpan,delta,markDelay] at t ⊢
    split_ifs <;> simp_all <;> try omega
    have k : w.val ≠ 0 := fun b => (show w ≠ 0 from by assumption) (Fin.ext b)
    omega
  have h := (slow_mark u w e).2.1.mpr (Or.inl f)
  rw [(active_decay u (loaded p₂) y e f).2.2] at d
  simp only [needed,h,ite_true]
  exact (drops _ (by decide) d).ge

/-- The measured costs decrease by at least one across a pair of actual
exposed reads linked by their recorded updates. -/
theorem tick_need (h : ticking i j) : need i ≥ need j + 1 := by
  by_cases o : anyExposed i.u
  · have v := consume i.u i.delay i.death j.death o (h.2.1 o)
    rw [show (repairControl i.u i.delay).2 = _ from h.2.2.2] at v
    exact v
  have clear := h.2.2.1 o
  have step := dim_mark i.u i.delay h.1
  have eq : (repairControl i.u i.delay).2 = _ := h.2.2.2
  rw [eq] at step
  have no : ¬(i.u.center.decaying = true ∨ due i.u i.delay) :=
    fun k => Bool.false_ne_true (clear.symm.trans (step.2.1.mpr k))
  have old : i.u.center.decaying = false := Bool.eq_false_iff.mpr (fun k => no (.inl k))
  have one : i.delay.val ≠ 1 := fun k => no (.inr (.inl k))
  have next : j.delay = (waitStep true i.delay).2 := step.2.2
  unfold need needed
  rw [old,clear,next]
  simp only [Bool.false_eq_true,ite_false]
  have t := i.delay.isLt
  have pos : 1 < markDelay := by decide
  suffices waitCost (waitStep true i.delay).2 + 1 ≤ waitCost i.delay by omega
  by_cases z : i.delay.val = 0
  · have a : waitCost i.delay = markDelay+1 := ite_eq_left z
    have b : waitCost (waitStep true i.delay).2 ≤ markDelay := by
      have c : (waitStep true i.delay).2 = loaded markDelay := by
        unfold waitStep
        split_ifs <;> simp_all
      rw [c,waitCost,ite_eq_right (show (loaded markDelay).val ≠ 0 by decide)]
      exact le_rfl
    omega
  have a : waitCost i.delay = i.delay.val := ite_eq_right z
  have b : (waitStep true i.delay).2.val = i.delay.val-1 := by
    unfold waitStep
    split_ifs <;> simp_all
  have c : waitCost (waitStep true i.delay).2 = i.delay.val-1 := by
    unfold waitCost
    rw [b,ite_eq_right (by omega)]
  omega

variable (x : ℕ → FrontRead s) {n : ℕ}

/-- The count of surviving calls is strictly below the measured
initial cost. The site's neighbors may change on every call. -/
theorem survived (e : ∀ m < n, ticking (x m) (x (m+1))) :
    need (x 0) ≥ n + need (x n) ∧ n < need (x 0) := by
  induction n with
  | zero => exact ⟨by simp,(need_range _).1⟩
  | succ n ih =>
    have k := (ih (fun m h => e m (by omega))).1
    have d := tick_need _ _ (e n (by omega))
    have p := (need_range (x (n+1))).1
    omega

end
end Gacs.Paper.Gap15
