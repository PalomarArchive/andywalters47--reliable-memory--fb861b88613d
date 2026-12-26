module

public import Gacs.Paper.Uniform.LiveParityCheckKeep

/-! §19.5. Project only the scalar information digits through Rand and the terminal pins. This ignores every parity lane, projecting neither the parity register nor scalar padding into an argument. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section


open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open scoped Classical Template.Eval
namespace Warp
open Systematic
variable {v : Visit} {i j t n b k : ℕ}

open Pulse Pulse.BusRun Systematic.Repair
variable {p : Plan} {m : ℕ} {V : Literal p m} {s : Level} {D : Seed s}
    {x : ℤ} {z r : ℕ} {y : Wave.Triple s}

def see (full : Prop) (k : ℕ) : Prop := 128 ≤ k ∨ k%2 = 0 ∧ full

def clip (full : Prop) (X : Thread) : Thread :=
  fun k => if see full k then X k else false

variable (full : Prop) (X : Thread)

theorem copied {a b : ℕ} (e : see full b ↔ see full a) :
    Systematic.transfer a b (clip full X) = clip full (Systematic.transfer a b X) := by
  funext k
  by_cases h : k = b
  · simp only [Systematic.transfer,h,clip,ite_true,e]
  simp only [Systematic.transfer,ite_eq_right h,clip]

theorem counted (b : ℕ) (w : b ≤ 3) :
    tallyInto b (clip full X) = clip full (tallyInto b X) := by
  funext k
  by_cases h : k = 2*b
  · subst k
    have c (k : ℕ) (e : k ≤ 21) : see full (2*k) ↔ full := by simp [see,show ¬ 128 ≤ 2*k by omega]
    simp only [tallyInto,clip,ite_true,c b (by omega),c 19 (by decide),c 20 (by decide),c 21 (by decide)]
    by_cases e : full <;> simp [e,Live.majority]
  simp only [tallyInto,ite_eq_right h,clip]

theorem masked (w : Visit) (c : Clock) :
    perform w c (clip full X) = clip full (perform w c X) := by
  unfold perform Systematic.setup Systematic.phase Systematic.stage
  split
  · split
    · have := (source_limits ((c.tick-c.unit)/(2*w.legalPeriod))).2
      dsimp only
      split
      · exact counted full X _ (by omega)
      next h =>
        split
        · rfl
        split <;> exact copied full X (by unfold see; by_cases f : full <;> simp [f]; omega)
    split_ifs <;> first | rfl | exact copied full X (by unfold see; by_cases f : full <;> simp [f])
  rfl

theorem projected {Y Z : Thread} {w : Visit} {c : Clock}
    (a : runs (perform w c) Y Z) : runs (perform w c) (clip full Y) (clip full Z) := by
  intro k h
  rw [masked]
  simp only [clip,a k h]


end Warp

end
end Gacs.Paper.Uniform.Live.Parity

