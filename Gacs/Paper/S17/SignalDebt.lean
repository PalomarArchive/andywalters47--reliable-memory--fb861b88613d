module

public import Gacs.Paper.S17.CutSignal

/-! 17.2 → elimination of a long false contact. A stale directed pin that can still reach the tip must receive a shorter predecessor or spend the actual thaw clock. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)
variable {s : Level} {j r : Bool} {n : ℕ} {z : Frost}

/-- Only a mark with this orientation and remaining distance
can be a source for the unresolved last-age lock. -/
def shortPin (j : Bool) (n : ℕ) (p : Pin) := points p j ∧ Fourteen.height p ≤ n

/-- The remaining cost is exactly the cost of an unwanted pulse
if that pulse can reach the tip in the requested direction. -/
def pinDebt (j : Bool) (n : ℕ) (z : Frost) :=
  if shortPin j n z.pin then drain (!j) false n z else 0

/-- The debt vanishes exactly when the physical pin is irrelevant.
It is always bounded by one full pending timer and its possible reload. -/
theorem pin_bounds (j : Bool) (n : ℕ) (z : Frost) :
    (pinDebt j n z = 0 ↔ ¬ shortPin j n z.pin) ∧ pinDebt j n z ≤ coolTime+1 := by
  unfold pinDebt
  split
  · rename_i h
    have g : foul (!j) false n z := by
      refine ⟨?_,h.2,fun y => ?_⟩
      · have k := h.1
        cases j <;> simp [points] at k <;> omega
      have l := h.1
      have m := y.1
      cases j <;> simp [points] at l m <;> omega
    exact ⟨(drain_bounds _ _ _ _).1.trans ⟨fun f => (f g).elim,fun f => (f h).elim⟩,
      (drain_bounds _ _ _ _).2⟩
  exact ⟨iff_of_true rfl (by assumption),Nat.zero_le _⟩

/-- A terminal mark is no short signal, and on the other side it is no signal at all. -/
theorem propped_short {h : Option Bool} (ok : n < reach ∨ h ≠ some j) :
    shortPin j n (propped h z).pin ↔ shortPin j n z.pin := by
  rcases propped_cases h z with e|⟨r,e,zero,eq⟩
  · rw [e]
  rw [eq]
  constructor
  · intro bad
    rcases ok with l|l
    · exact absurd bad.2 (by rw [farMark_height]; omega)
    have ne : j = !r := by
      cases j <;> cases r <;> simp_all
    exact absurd (ne ▸ bad.1) (farMark_points r).2
  intro bad
  have g := bad.1
  cases j <;> simp [points,zero] at g

theorem propped_debt {h : Option Bool} (ok : n < reach ∨ h ≠ some j) :
    pinDebt j n (propped h z) = pinDebt j n z := by
  rcases propped_cases h z with e|⟨r,e,zero,eq⟩
  · rw [e]
  have old : ¬shortPin j n z.pin := by
    intro bad
    have g := bad.1
    cases j <;> simp [points,zero] at g
  rw [(pin_bounds _ _ _).1.mpr old,(pin_bounds _ _ _).1.mpr (mt (propped_short ok).mp old)]

/-- A call with no assignment decrements the debt or clears the pin. -/
theorem pin_pays :
    pinDebt j n (clearPulse z) = 0 ∨ pinDebt j n (clearPulse z) < pinDebt j n z := by
  by_cases h : shortPin j n (clearPulse z).pin
  · have nonzero : (clearPulse z).pin.val ≠ 0 := by
      have g := h.1
      cases j <;> simp [points] at g <;> omega
    have q : (clearPulse z).pin = z.pin := (clear_kept nonzero).2
    have old := h
    rw [q] at old
    rw [pinDebt,ite_eq_left h,pinDebt,ite_eq_left old]
    exact pays
  exact Or.inl ((pin_bounds _ _ _).1.mpr h)

/-- Fresh exposure toward the other side cannot create this
direction of pulse. -/
theorem pin_fresh {b : Bool} (k : r ≠ j) : pinDebt j n (freshPulse r b) = 0 := by
  apply (pin_bounds _ _ _).1.mpr
  intro h
  have p := h.1
  cases j <;> cases r <;> simp [freshPulse,points,mark,sign] at k p

/-- A received pin can only take a debt if its source has a
debt of the same direction and one smaller radius. -/
theorem pin_copy (h : running z.pin) (w : points z.pin r)
    (older : r = j → ¬shortPin j n z.pin) :
    pinDebt j (n+1) (sendPulse z r h) = 0 := by
  rw [(pin_bounds _ _ _).1]
  intro newer
  obtain ⟨count,side⟩ := directed z.pin r h w
  change shortPin j (n+1) (transfer z.pin r h) at newer
  have eq : r = j := by
    have e := newer.1
    cases r <;> cases j <;> simp [points] at e side ⊢ <;> omega
  subst r
  exact older rfl ⟨w,by have y := newer.2; rw [count] at y; omega⟩

/-- Only the neighboring signal on the stated rear side matters.
The other port is arbitrary, including a missing or a damaged letter. -/
theorem pin_decreases (u : Input (Marked s)) (w : Counter coolTime)
    (edge : paired (rows u) j) (old : ¬shortPin j n (u.side j).frozen) :
    pinDebt j (n+1) (exposedPulse u w) = 0 ∨
      pinDebt j (n+1) (exposedPulse u w) < pinDebt j (n+1) (frost u.center w) := by
  have fresh (r : Bool) (h : exposed (rows u) r) : r ≠ j := by
    rintro rfl
    exact h.2.1 edge
  have receive (r : Bool) (h : receives (rows u) r) :=
    pin_copy (z:=frost (u.side r) (loaded coolTime)) h.2.1 h.2.2
      (n:=n) (j:=j) (by rintro rfl; exact old)
  unfold exposedPulse emit
  split
  · rename_i g; exact Or.inl (pin_fresh (fresh _ g.1))
  split
  · rename_i g; exact Or.inl (pin_fresh (fresh _ g.1))
  split
  · rename_i g; exact Or.inl (pin_fresh (fresh _ g.1))
  split
  · rename_i g; exact Or.inl (pin_fresh (fresh _ g.1))
  split
  · rename_i g; exact Or.inl (receive _ g.1)
  split
  · rename_i g; exact Or.inl (receive _ g)
  exact pin_pays

/-- Past `delta` a level needs only one call. The tip neither starts such a signal nor reads
one a level lower, and a silent call keeps no far marker. -/
theorem far_call (u : Input (Marked s)) (w : Counter coolTime) (far : delta ≤ n)
    (quiet : ¬exposed (rows u) j)
    (source : paired (rows u) j → ¬shortPin j n (u.side j).frozen)
    (self : ¬shortPin j n u.center.frozen) :
    ¬shortPin j (n+1) (exposedPulse u w).pin := by
  have fresh (r : Bool) (h : exposed (rows u) r) : r ≠ j := by
    rintro rfl
    exact quiet h
  have none {z : Frost} (h : pinDebt j (n+1) z = 0) : ¬shortPin j (n+1) z.pin :=
    (pin_bounds _ _ _).1.mp h
  have receive (r : Bool) (h : receives (rows u) r) :=
    pin_copy (z:=frost (u.side r) (loaded coolTime)) h.2.1 h.2.2
      (n:=n) (j:=j) (by rintro rfl; exact source h.1)
  unfold exposedPulse emit
  split
  · rename_i g; exact none (pin_fresh (fresh _ g.1))
  split
  · rename_i g; exact none (pin_fresh (fresh _ g.1))
  split
  · rename_i g; exact none (pin_fresh (fresh _ g.1))
  split
  · rename_i g; exact none (pin_fresh (fresh _ g.1))
  split
  · rename_i g; exact none (receive _ g.1)
  split
  · rename_i g; exact none (receive _ g)
  intro h
  have nonzero : (clearPulse (frost u.center w)).pin.val ≠ 0 := by
    have g := h.1
    cases j <;> simp [points] at g <;> omega
  obtain ⟨near,same⟩ := clear_kept nonzero
  rw [same] at h
  exact self ⟨h.1,(not_lt.mp near).trans far⟩

end
end Gacs.Paper.Seventeen
