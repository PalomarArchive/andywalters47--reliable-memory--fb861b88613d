module

public import Gacs.Paper.Uniform.LivePassClock

/-! §19.1. Before taking a majority, show that each scratch bank
actually received its own copy. No initial scratch state is required. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve Template Access
open scoped Classical
noncomputable section

open Seventeen Desk Desk.Wave
open scoped Template.Eval

/-- The three physical source banks containing the old information. -/
def kept (x y : Thread) := ∀ i, 1 ≤ i → i ≤ 3 → y (2*i) = x (2*i)

theorem needSource {i : ℕ} (a : 1 ≤ i) (b : i ≤ 3) : needed (2*i) := by
  unfold needed watch; omega

theorem needCheck {i : ℕ} (b : i < 3) : needed (38+2*i) := by
  unfold needed watch; omega

theorem kept.refl (x : Thread) : kept x x := fun _ _ _ => rfl

theorem kept.trans {x y z : Thread} (a : kept x y) (b : kept y z) : kept x z :=
  fun i l u => (b i l u).trans (a i l u)

theorem runs.initial {x y : Thread} (a : runs id x y) : kept x y :=
  fun _ l u => a _ (needSource l u)

theorem runs.unchanged {a b : ℕ} {x y : Thread} (h : runs (transfer a b) x y)
    (s : 6 < b) : kept x y := by
  intro i l u
  rw [h _ (needSource l u),transfer,ite_eq_right (by omega)]

def copies (b n : ℕ) (x y : Thread) :=
  kept x y ∧ ∀ i, i < n → y (38+2*i) = x (2*b)

def encodeCheck (v : Visit) (b i k : ℕ) : Action :=
    if k < v.gap then id
    else if k < v.gap + v.code then transfer (2*b) 36
    else transfer 36 (38+2*i)

variable (v : Visit)

theorem costs : 0 < v.gap ∧ 0 < v.code ∧ 0 < span v ∧ 0 < v.legalPeriod := by
  have h := (stages v.s).1
  have g : 0 < v.gap := by unfold Visit.gap; omega
  have k : 0 < v.code := Nat.mul_pos (by omega) (by omega)
  unfold span Visit.legalPeriod
  omega

theorem written {x : ℕ → Thread} {b i : ℕ} (n : i < 3) (l : 1 ≤ b) (u : b ≤ 3)
    (p : ScheduleAt x (span v) (encodeCheck v b i)) :
    kept (x 0) (x (span v)) ∧ (x (span v)) (38+2*i) = x 0 (2*b) ∧
      ∀ j < i, x (span v) (38+2*j) = x 0 (38+2*j) := by
  obtain ⟨g,q,_⟩ := costs v
  have e : runs id (x 0) (x v.gap) := by
    apply p (by unfold span; omega) g _ same
    intro a _ k; rw [encodeCheck,ite_eq_left k]
  have a : runs (transfer (2*b) 36) (x v.gap) (x (v.gap+v.code)) := by
    apply p (by unfold span; omega) (by omega) _ (copying (.inl (needSource l u)))
    intro k m h; rw [encodeCheck,ite_eq_right (not_lt.mpr m),ite_eq_left h]
  have z : runs (transfer 36 (38+2*i)) (x (v.gap+v.code)) (x (span v)) := by
    apply p le_rfl (by unfold span; omega) _ (copying (.inl (by unfold needed watch; omega)))
    intro k m _; rw [encodeCheck,ite_eq_right (by omega),ite_eq_right (by omega)]
  refine ⟨(e.initial.trans (a.unchanged (by decide))).trans (z.unchanged (by omega)),?_,?_⟩
  · rw [z _ (needCheck n),transfer,ite_eq_left rfl,a 36 (by unfold needed watch; omega),
        transfer,ite_eq_left rfl,e.initial b l u]
  intro j y
  have m := needCheck (show j < 3 by omega)
  rw [z _ m,transfer,ite_eq_right (by omega),a _ m,transfer,ite_eq_right (by omega),e _ m]
  rfl

end
end Gacs.Paper.Uniform.Live.Systematic
