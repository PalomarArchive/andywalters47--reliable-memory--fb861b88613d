module

public import Gacs.Paper.S17.Suture
public import Gacs.Paper.S14.Serve

/-! Lemma 17.2(4) for §20. A directed 14.17 pulse carries
the requested sign along the same incoming sibling links. Keep
its original delayed thaw, including an initially damaged zero
timer. These are the finite-field projections for Heal-sync. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)
open Fourteen (Pin)
variable {s : Level}

structure Frost where
  pin : Pin
  rise : Bool
  keep : Counter coolTime
  deriving Fintype

def frost (x : Marked s) (p : Counter coolTime) : Frost := ⟨x.frozen,x.raise,p⟩

/-- A marker farther than `delta` from its tip is dropped at the first call that does not renew it. -/
def farPulse (z : Pin) := delta < Fourteen.height z

instance : DecidablePred farPulse := fun z => Nat.decLt delta (Fourteen.height z)

def clearPulse (z : Frost) : Frost :=
  if farPulse z.pin then ⟨Fourteen.blank,z.rise,loaded coolTime⟩
  else ⟨(thaw none z.pin z.keep).1,z.rise,(thaw none z.pin z.keep).2⟩

def sendPulse (z : Frost) (j : Bool) (h : running z.pin) : Frost :=
  ⟨transfer z.pin j h,z.rise,loaded coolTime⟩

def freshPulse (j k : Bool) : Frost := ⟨mark j,k,loaded coolTime⟩

/-- The terminal mark of a member waiting for support on the given side. It is at the
full reach, so no neighbor ever receives it. -/
def farMark (r : Bool) : Pin := ⟨(reach:ℤ)*sign r,by cases r <;> decide⟩

/-- A member short of support holds its own terminal mark when it has no other one. -/
def propped (h : Option Bool) (z : Frost) : Frost :=
  match h with
  | none => z
  | some r => if z.pin.val = 0 then ⟨farMark r,z.rise,loaded coolTime⟩ else z

theorem propped_ne (h : Option Bool) {z : Frost} (n : z.pin.val ≠ 0) : propped h z = z := by
  cases h
  · rfl
  exact ite_eq_right n

theorem propped_pin (h : Option Bool) {z : Frost} (n : z.pin.val ≠ 0) :
    (propped h z).pin.val ≠ 0 := by rwa [propped_ne h n]

/-- Either nothing changed, or the pin is the terminal mark. -/
theorem propped_cases (h : Option Bool) (z : Frost) :
    propped h z = z ∨ ∃ r, h = some r ∧ z.pin.val = 0 ∧ (propped h z).pin = farMark r := by
  cases h with
  | none => exact .inl rfl
  | some r =>
    by_cases n : z.pin.val = 0
    · exact .inr ⟨r,rfl,n,by rw [propped,ite_eq_left n]⟩
    exact .inl (propped_ne _ n)

theorem propped_rise (h : Option Bool) (z : Frost) : (propped h z).rise = z.rise := by
  cases h
  · rfl
  unfold propped
  dsimp only
  split_ifs <;> rfl

theorem farMark_height (r : Bool) : Fourteen.height (farMark r) = reach := by
  cases r <;> decide

theorem farMark_points (r : Bool) : points (farMark r) r ∧ ¬points (farMark r) (!r) := by
  have w : (reach:ℤ) = 63 := rfl
  cases r <;> simp [points,farMark,sign,w]

def rows (u : Input (Marked s)) : Input (Cell s) :=
  ⟨u.center.toCell,fun j => (u.side j).toCell,u.adjacent⟩

def ask (u : Input (Marked s)) (j : Bool) :=
  decide (0 < jump true u.center.toCell (u.side j).toCell)

def emit (u : Input (Marked s)) (p : Counter coolTime) :=
  if discrepancy (rows u) false then freshPulse false (ask u false)
  else if discrepancy (rows u) true then freshPulse true (ask u true)
  else if l : leftNearer (rows u) then sendPulse (frost (u.side false) (loaded coolTime)) false l.1.2.1
  else if r : receives (rows u) true then sendPulse (frost (u.side true) (loaded coolTime)) true r.2.1
  else clearPulse (frost u.center p)

/-- Erasing the correction sign gives exactly the existing
direction-corrected 14.17 rule and its own original timer. -/
theorem projected (u : Input (Marked s)) (p : Counter coolTime)
    (short : ¬farPulse (rows u).center.frozen) :
    ((emit u p).pin,(emit u p).keep) = signedFreeze (rows u) p := by
  have silent : clearPulse (frost u.center p) =
      ⟨(thaw none u.center.frozen p).1,u.center.raise,(thaw none u.center.frozen p).2⟩ :=
    ite_eq_right short
  unfold emit signedFreeze incoming
  rw [silent]
  split_ifs <;> rfl

/-- The silent call on a marker within `delta` is the old thaw. -/
theorem clear_near {z : Frost} (short : ¬farPulse z.pin) :
    clearPulse z = ⟨(thaw none z.pin z.keep).1,z.rise,(thaw none z.pin z.keep).2⟩ := ite_eq_right short

/-- A silent call always drops a marker beyond `delta`. -/
theorem clear_far {z : Frost} (far : farPulse z.pin) :
    clearPulse z = ⟨Fourteen.blank,z.rise,loaded coolTime⟩ := ite_eq_left far

/-- What survives a silent call was near, and is unchanged. -/
theorem clear_kept {z : Frost} (kept : (clearPulse z).pin.val ≠ 0) :
    ¬farPulse z.pin ∧ (clearPulse z).pin = z.pin := by
  have short : ¬farPulse z.pin := by
    intro far; rw [clear_far far] at kept; exact kept rfl
  rw [clear_near short] at kept ⊢
  exact ⟨short,(silent_cost z.pin z.keep kept).1⟩

def rightMark (j k : Bool) (z : Frost) := points z.pin j ∧ z.rise = k

def foul (j k : Bool) (d : ℕ) (z : Frost) :=
  z.pin.val ≠ 0 ∧ Fourteen.height z.pin ≤ d ∧ ¬rightMark j k z

def drain (j k : Bool) (d : ℕ) (z : Frost) :=
  if foul j k d z then if z.keep.val = 0 then coolTime+1 else z.keep.val else 0

variable {j k : Bool} {d : ℕ} {z : Frost}

/-- A zero work value is exactly the absence of a bad mark up to
the specified distance. The maximum work is coolTime+1. -/
theorem drain_bounds (j k : Bool) (d : ℕ) (z : Frost) :
    (drain j k d z = 0 ↔ ¬foul j k d z) ∧ drain j k d z ≤ coolTime+1 := by
  have l := z.keep.isLt
  unfold drain
  split_ifs <;> simp_all

/-- A retained wrong mark cannot have a reloaded timeout after
silent service. It either clears or pays one unit. -/
theorem pays :
    drain j k d (clearPulse z) = 0 ∨ drain j k d (clearPulse z) < drain j k d z := by
  by_cases g : foul j k d (clearPulse z)
  · have short := (clear_kept g.1).1
    have w : (clearPulse z).pin = z.pin := (clear_kept g.1).2
    have v : (clearPulse z).rise = z.rise := by rw [clear_near short]
    have h : foul j k d z := by
      unfold foul rightMark at g
      rw [w,v] at g
      exact g
    have r : z.keep.val ≠ 1 := by
      intro x
      have p := g.1
      rw [clear_near short] at p
      simp [thaw,fires,x,Fourteen.blank] at p
    right
    rw [drain,ite_eq_left g,drain,ite_eq_left h,clear_near short]
    by_cases t : z.keep.val = 0
    · simp [thaw,waitStep,t,loaded,coolTime]
    have o : z.keep.val - 1 ≠ 0 := by omega
    simp only [thaw,waitStep,Bool.not_true,Bool.false_or,decide_eq_true_eq,
      ite_eq_right t,ite_eq_right r,ite_eq_right o]
    omega
  exact Or.inl ((drain_bounds _ _ _ _).1.mpr g)

/-- With the wrong shorter marks absent at the sender, a transfer
cannot produce a wrong mark at the next distance. -/
theorem clean_copy {r : Bool} (h : running z.pin) (w : points z.pin r)
    (g : ¬foul j k d z) : ¬foul j k (d+1) (sendPulse z r h) := by
  obtain ⟨e,f⟩ := directed z.pin r h w
  rintro ⟨_,l,t⟩
  change Fourteen.height (transfer z.pin r h) ≤ _ at l
  rw [e] at l
  have n : z.pin.val ≠ 0 := by cases r <;> simp [points] at w <;> omega
  have a : rightMark j k z := by_contra fun d => g ⟨n,by omega,d⟩
  obtain ⟨m,p⟩ := a
  have b : r = j := by cases r <;> cases j <;> simp [points] at w m ⊢ <;> omega
  subst r
  exact t ⟨f,p⟩

end
end Gacs.Paper.Seventeen
