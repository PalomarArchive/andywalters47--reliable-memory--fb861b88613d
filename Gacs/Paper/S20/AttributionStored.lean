module

public import Gacs.Paper.S20.AttributionTarget

/-! §19.5 and §20.6 → §21.8. The accepted physical word at the
retained date determines the displayed bit. Acceptance with four
bursts is used exactly as supplied. No two-burst closeness premise. -/

@[expose] public section

namespace Gacs.Paper.Twenty.Attribution
open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen
open scoped Classical ENNReal
noncomputable section
variable {b : Bottom} (q : Scheme b) (w : Sample b)
    (n : ℕ) (x : ℤ) (a : ℕ)

variable (ink : Ink (q.read n))

/-- The color of the cells which carry the word. -/
def savedColor (z : ℤ) (t : Time) :=
  (q.read n).tracks.hue (Nineteen.block (atLevel b n) (floorAt q.levels n) (hist (scheme q) n w) z t)

include ink in
/-- Extract the actual last snapshot, its retained word (which can
pre-date the snapshot), acceptance, and the resulting displayed bit. -/
theorem from_visible {z : ℤ} {r : Time} (p : live q w (n+1) r z) :
    ∃ d u, Nineteen.last (q.read n) (hist (scheme q) n w) z d r ∧
      currentWord (q.read n) (hist (scheme q) n w) z u d ∧
      Nineteen.accepted (q.read n).tracks
        (Nineteen.block (atLevel b n) (floorAt q.levels n) (hist (scheme q) n w) z u) ∧
      (visible q w (n+1) z r).color 0 = savedColor q w n z u := by
  obtain ⟨d,last,⟨u,word,acc⟩,atRow⟩ := actual (q.read n) _ (grid q w n) p
  refine ⟨d,u,last,word,acc,?_⟩
  have read := retained_at (grid q w n) word
  have full : (floorAt q.levels (n+1)).L.present (letter (q.read n).tracks
      (Nineteen.block (atLevel b n) (floorAt q.levels n) (hist (scheme q) n w) z u)) := by
    refine (content_present _).mp ?_
    erw [← read]
    unfold live at p
    erw [next_history,atRow] at p
    exact p
  erw [visible,next_history,atRow,fromRow,read,content,ink.field _ _ full]
  rfl

/-- A matching observation can be anywhere in the common neighborhood
of all base pitches that intersect the lower tile. -/
def matchUp (c : Strong.Word 1) :=
  ∃ z r, |z-x|+B b.plan.R n ≤ 2*(B b.plan.R (n+1):ℤ) ∧ seenAt q w n a z r ∧
    (visible q w (n+1) z r).color = c

theorem represented {y : ℤ} {t : Time} (inTile : across b.plan n x y)
    (p : live q w n t y) (copy : matchUp q w n x a (visible q w n y t).color) :
    Lineage (scheme q) w n x a y t (visible q w n y t) := by
  obtain ⟨z,r,near,⟨date,showing⟩,eq⟩ := copy
  let W : ℤ := B b.plan.R (n+1)
  let k := if x ≤ z then z-W+1 else z+W-1
  have pos : 0 < B b.plan.R n := (scales_pos b.plan.large n).1
  have big : 23*B b.plan.R n ≤ B b.plan.R (n+1) := (Eleven.step b.plan.large n).bigW
  rw [abs_eq_max_neg] at near
  have paid : downArea b.plan n x k := by
    unfold downArea trickleReach
    dsimp [k,W]
    split <;> rw [abs_eq_max_neg] <;> omega
  have over : SelfOrg.across b.plan (n+1) k z := by
    unfold SelfOrg.across
    dsimp [k,W]
    split <;> rw [abs_lt] <;> omega
  refine .represented (displayed q w n t p) paid over date (displayed q w (n+1) r showing) ?_ eq.symm
  unfold SelfOrg.across at inTile
  rw [abs_lt] at inTile ⊢
  omega

end
end Gacs.Paper.Twenty.Attribution
