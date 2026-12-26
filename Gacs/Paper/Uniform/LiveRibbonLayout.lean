module

public import Gacs.Paper.Uniform.LiveRibbonSpan
public import Gacs.Paper.Uniform.LiveLocalCalendar

/-! §§19.7–11. The two calls on the central spread window
and every other low-band operation during one check pass.
The identity Pl-trans interval is paid in full. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.Repair
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z : ℕ}


def scratch (u : Bool) := if u then Slot.plUpdate 1 else Slot.decoded
def votedSlot (u : Bool) := if u then Slot.updated else Slot.refresh
def scan (w : Visit) (u : Bool) := w.gap + (if u then 2*w.code else 0)
def writeAt (w : Visit) (u : Bool) :=
  w.gap + (if u then 6*w.code + Live.span w.s else 2*w.code)
def sliceOp (w : Visit) (u : Bool) (r t : ℕ) :=
  if t < w.gap then fun _ => Act.keep else
  let j := t-w.gap
  if u then
    if j < 6*w.code then
      let k := j/(2*w.code)
      modify (Slot.plUpdate k) (copyAct (Slot.toUpdate k))
    else if j < 6*w.code+Live.span w.s then fun _ => Act.keep else
      modify (Slot.check r) (copyAct (Slot.plUpdate 1))
  else if j < 2*w.code then modify Slot.decoded (copyAct Slot.refresh)
  else modify (Slot.check r) (copyAct Slot.decoded)

variable (w : Visit) (u : Bool) {r : ℕ}

theorem lengthCode : 0 < w.code := Nat.mul_pos (by omega) (by have := (stages w.s).1;omega)

theorem third (t : ℕ) (a : t < 6*w.code) : t/(2*w.code) < 3 := by
  apply (Nat.div_lt_iff_lt_mul (by have := lengthCode w;omega)).mpr
  omega

theorem total : w.runSlice u = writeAt w u + 2*w.code := by
  unfold Visit.runSlice writeAt
  cases u <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem scanned : scan w u + 2*w.code ≤ writeAt w u := by
  unfold scan writeAt
  cases u <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem literalOp (e : r < 3) (t : ℕ) :
    installs (w.slice u r t) (sliceOp w u r t) := by
  have bound : Slot.check r < 30 := by unfold Slot.check;omega
  unfold Visit.slice sliceOp
  dsimp only
  split
  · exact installs_idle
  split
  · split
    · rename_i h
      have a := third w _ h
      exact installs_copy _ _ _ _ _ _ (by unfold Slot.plUpdate;omega)
    split
    · exact installs_idle
    exact installs_copy _ _ _ _ _ _ bound
  split
  · exact installs_copy _ _ _ _ _ _ (by decide)
  exact installs_copy _ _ _ _ _ _ bound

theorem stageScan (r : ℕ) (b : t < 2*w.code) :
    sliceOp w u r (scan w u+t) = modify (scratch u) (copyAct (firstTarget u)) := by
  have d : (2*w.code+t)/(2*w.code) = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  cases u <;> simp only [sliceOp,scan,Nat.add_assoc,Nat.add_sub_cancel_left,
      ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)),
      Bool.false_eq_true,ite_false,ite_true,scratch,firstTarget,Nat.zero_add,b,
      show 2*w.code+t < 6*w.code by omega,d]

theorem stageWrite (r : ℕ) (t : ℕ) :
    sliceOp w u r (writeAt w u+t) = modify (Slot.check r) (copyAct (scratch u)) := by
  unfold sliceOp writeAt scratch
  dsimp only
  cases u <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> split_ifs <;>
    first | rfl | omega

def away (r k : ℕ) :=
  k ≠ Slot.check r ∧ k ≠ Slot.decoded ∧ (k < Slot.plUpdate 0 ∨ Slot.plUpdate 2 < k)

theorem skip (r t k : ℕ) (e : away r k) : sliceOp w u r t k = .keep := by
  unfold away Slot.plUpdate at e
  unfold sliceOp
  dsimp only
  split
  · rfl
  split
  · split
    · rename_i lt
      have a := third w _ lt
      have miss (i : ℕ) (z : i < 3) : k ≠ Slot.plUpdate i := by
        intro q
        unfold Slot.plUpdate at q
        rcases e.2.2 with v|v <;> omega
      exact ite_eq_right (miss _ a)
    split
    · rfl
    exact ite_eq_right e.1
  split
  · exact ite_eq_right e.2.1
  exact ite_eq_right e.1

theorem retained (r t : ℕ) (e : scan w u + 2*w.code ≤ t)
    (f : t < writeAt w u) : sliceOp w u r t (scratch u) = .keep := by
  cases u
  · simp only [scan,writeAt,Bool.false_eq_true,ite_false] at e f; omega
  simp only [scan,writeAt,ite_true] at e f
  simp only [sliceOp,scratch,ite_true,ite_eq_right (show ¬t<w.gap by omega)]
  split
  · have k : 2 ≤ (t-w.gap)/(2*w.code) :=
      (Nat.le_div_iff_mul_le (by have := lengthCode w;omega)).mpr (by omega)
    exact ite_eq_right (by unfold Slot.plUpdate;omega)
  rw [ite_eq_left (show t-w.gap < 6*w.code+Live.span w.s by omega)]


end
end Gacs.Paper.Uniform.Live.Systematic.Repair
