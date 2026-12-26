module

public import Gacs.Paper.S17.Lead

/-! 14.22 → 15.14, 16.4 and the initial fields of 17.2.
On an unexposed segment with no higher neighbor, a target
load either has already fallen or spends one actual clearing
call. The count may have been zero when the segment began. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene)
open Gap15 (ClearClock)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ}
    {u v t a b : Time} {f : Gap15.Fields A} {q : ℕ}

def reloadCost {m : ℕ} (w : Counter m) := if w.val = 0 then m+1 else w.val

/-- One possible reload at zero, then a strict countdown
until the assignment. This also covers a damaged timer. -/
theorem reload_charge (m : ℕ) (positive : 0 < m) (w : Counter m) :
    0 < reloadCost w ∧ reloadCost w ≤ m+1 ∧
    ((waitStep true w).1 ≠ true → reloadCost (waitStep true w).2 < reloadCost w) := by
  have b := w.isLt
  refine ⟨by unfold reloadCost; split <;> omega,
    by unfold reloadCost; split <;> omega,?_⟩
  intro d
  have k := mt (fires w).mpr d
  by_cases z : w.val = 0
  · simp [waitStep,z,reloadCost,loaded,positive.ne']
  simp [waitStep,z,k,reloadCost]
  split <;> omega

def atCeiling (c : ClearClock f q) (k : ℕ) (z : S) :=
  if (A.F z).kind.live ∧ k ≤ (f.repair z).healing.val then reloadCost (c.wait z) else 0

/-- If all neighboring displays are at most k, then every
unexposed surviving call with a load at least k either
drops below k or decreases its reload cost. -/
theorem charge_clear (c : ClearClock f q) (k : ℕ)
    (positive : 0 < q) (level : 0 < k) (m : member A x b)
    (clean : ¬anyExposed (readAt f x b))
    (sides : ∀ j, ¬endPort (readAt f x b).center j →
      ((readAt f x b).side j).healing.val ≤ k)
    {z : S} (w : Ten.produced A.M.L A.M.Tr
      (Gap15.Fields.nearby (A:=A) x b) z) :
    atCeiling c k z = 0 ∨ atCeiling c k z < atCeiling c k (A.h x b) := by
  by_cases alive : (A.F z).kind.live ∧ k ≤ (f.repair z).healing.val
  · right
    have live : (A.F (A.h x b)).kind.live := by rw [show (A.F _).kind = _ from m]; trivial
    obtain ⟨_,_,real,y⟩ := c.update _ _ w (by
      change (f.repair (A.h x b)).kind.live
      rw [f.actor]; exact live) (by rw [f.actor]; exact alive.1)
    rw [real ⟨atTime A.h b,x,rfl⟩] at y
    have eq := congrArg Prod.fst y
    have timer := congrArg (fun z => z.2.2.2) y
    let fire := waitStep (decide (¬anyExposed (readAt f x b) ∧ ¬Fourteen.higher (readAt f x b)))
      (c.wait (A.h x b))
    change (if fire.1 then 0 else (f.repair (A.h x b)).healing) = (f.repair z).healing at eq
    change fire.2 = c.wait z at timer
    have no : fire.1 ≠ true := by
      intro g
      rw [ite_eq_left g] at eq
      have j := alive.2
      rw [←eq] at j
      exact level.not_ge j
    rw [ite_eq_right no] at eq
    have lower : k ≤ (f.repair (A.h x b)).healing.val := eq.symm ▸ alive.2
    have low : ¬Fourteen.higher (readAt f x b) := by
      rintro ⟨j,o,h⟩
      exact h.not_ge ((sides j o).trans lower)
    have a : fire = waitStep true (c.wait (A.h x b)) := by simp [fire,clean,low]
    rw [a] at timer no
    rw [atCeiling,atCeiling,ite_eq_left alive,ite_eq_left (And.intro live lower),←timer]
    exact (reload_charge _ positive _).2.2 no
  left
  rw [atCeiling,ite_eq_right alive]

/-- After q+2 upper periods, a column with no exposure and
with both observed loads at most k has load strictly below k,
even if its original load was larger. -/
theorem below_ceiling (h : MemberRun A x u t) (c : ClearClock f q)
    (k : ℕ) (positive : 0 < q) (level : 0 < k)
    (clean : ∀ b ∈ Set.Icc u t, ¬anyExposed (readAt f x b))
    (sides : ∀ b ∈ Set.Icc u t, ∀ j, ¬endPort (readAt f x b).center j →
      ((readAt f x b).side j).healing.val ≤ k)
    (dur : u+tau (q+1) A.M.P.upper ≤ t) :
    (f.repair (A.h x t)).healing.val < k := by
  have rule : acts A.M A.h x u t (atCeiling c k) := fun b _ l e w =>
    charge_clear c k positive level (h.live _ ⟨l,e⟩) (clean b ⟨l,e⟩) (sides b ⟨l,e⟩) w
  have bound : ∀ z, atCeiling c k z ≤ q+1 := by
    intro z
    unfold atCeiling
    split
    · exact (reload_charge _ positive _).2.1
    exact Nat.zero_le _
  have z := ready h.run bound rule dur
  by_contra! y
  rw [atCeiling,ite_eq_left (And.intro (h.active ⟨h.first,le_rfl⟩) y)] at z
  exact (reload_charge _ positive _).1.ne' z

end
end Gacs.Paper.Seventeen
