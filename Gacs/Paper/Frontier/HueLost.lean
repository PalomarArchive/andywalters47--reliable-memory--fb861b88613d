module

public import Gacs.Paper.Frontier.HueCause
public import Gacs.Paper.Frontier.HueArm
public import Gacs.Paper.Time19.PressureIntent

/-! §§14.6, 14.16, 21.12. The cell that sends another one away, with its place and date. It stands across a gap of less than one
width. It is an arm or a member, or a germ of the same color while the lost cell carries no mark. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Splice
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open SelfOrg Control FirstHue
open scoped Control
open Time19.Chase.Pressure (intend sends_ink)
variable {p : Design} {δ : ℝ}

section call
variable {s : Level} {i : Ten.Input (Control.S s)} {d : Control.D s}

/-- A germ was a germ or a dormant cell one call before. -/
theorem before_germ (step : Follows i d) (on : i.center.2.kind ≠ .vac) (germ : d.kind = .germ) :
    i.center.2.kind = .germ ∨ i.center.2.kind = .latent := by
  by_cases lat : i.center.2.kind = .latent
  · exact .inr lat
  left
  obtain ⟨_,⟨_,go⟩|⟨_,_,go⟩⟩ := step.survivor ⟨on,lat⟩ (by rw [germ]; decide)
  · have same : d.kind = i.center.2.kind := by rw [step.kind,go]; rfl
    exact same.symm.trans germ
  have m : d.kind = .member := by rw [step.kind,go]; rfl
  exact absurd (germ.symm.trans m) (by decide)

/-- An arm request comes from an outgoing arm order. -/
theorem request_order {j g : Bool} (q : extRequest i j g) :
    (i.side j).2.repair.wish (!j) = Fourteen.ext g (!j) := q.2.2.2.1

end call

/-- A live germ far from damage shows its own color and has no arm order out. -/
theorem germ_face {j : Stage p δ} {y : ℤ} {t : Time} (init : j.startBirth)
    (guarded : ∀ v ≤ t, Fourteen.guard j.M j.h y v true) (germ : (j.data y t).kind = .germ) :
    (j.data y t).raise = (j.data y t).core.val.color ∧
      ∀ r, (j.data y t).sprout.wish r = .latent ∨ (j.data y t).sprout.wish r = .germ := by
  have on : j.present y t := (p.present _ _).mpr (by change (j.data y t).kind ≠ .vac; rw [germ]; decide)
  obtain ⟨r,q,_,_,pr,seen,step⟩ := prior_call init guarded on (fun f => by
    have l : (j.data y t).kind = .latent := f.1
    exact absurd (germ.symm.trans l) (by decide))
  have occ : (j.inputAt y q).center.2.kind ≠ .vac := by rw [seen]; exact (p.present _ _).mp pr
  have old := before_germ step occ germ
  refine ⟨sends_ink step (fun m => ?_) germ,intend step old (by rw [germ]; decide)⟩
  rcases old with h|h <;> exact absurd (m.symm.trans h) (by decide)

#print axioms germ_face
end
end Gacs.Paper.Frontier.Cradle.Splice
