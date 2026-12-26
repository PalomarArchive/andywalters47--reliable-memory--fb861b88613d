module

public import Gacs.Paper.Frontier.HueCover
public import Gacs.Paper.Frontier.HueArm

/-! §21.12. The physical first-source argument from CLAUDE_6 (#7070, #7073)
at the frontier. A first wrong cell caused by an isolated birth is excluded
by the already paid startup coverage. Only a source one pitch away remains. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Splice
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open SelfOrg Control FirstHue
open scoped Control

/-- Every actual inner member has the message color through the first
suspect date. This includes member sites inside the padded gap. -/
def InnerMembersThrough {p : Design} {δ : ℝ} (R : Rise p δ) (u : Time) : Prop :=
  ∀ {o x : ℤ} {b : Time} {d : Bool}, inner R o → b ≤ u →
    Owned (lower R) o x b d → d = R.m.msg 0

/-- A wrong arm or member in the inner region requires an earlier
wrong arm or member just beyond its rim. -/
def SolidSource {p : Design} {δ : ℝ} (R : Rise p δ) (u : Time) : Prop :=
  ∀ {y : ℤ} {t : Time}, |y-R.x| ≤ 195*Lift21.big p.plan R.n → t ≤ u → Wrong R y t →
    ∃ z v, v < t ∧ Wrong R z v ∧ 195*Lift21.big p.plan R.n < |z-R.x| ∧
      |z-R.x| ≤ 195*Lift21.big p.plan R.n+(B p.plan.R R.n:ℤ)

/-- The remaining case has an earlier wrong neighbor just outside the
protected set and no wrong member of an inner colony through this date. -/
def RimAt {p : Design} {δ : ℝ} (R : Rise p δ) (P : ℤ) : Prop :=
  ∀ l h : ℤ, l ≤ h → h-l ≤ 7*Lift21.span p.plan R.n → 3*(h-l) < Lift21.big p.plan R.n →
    StartStrip R l h →
    (∀ y, |y-R.x| ≤ 300*Lift21.big p.plan R.n → ∀ v : Time, v ≤ start p.plan R.n →
      (lower R).present y v → (y+((lower R).M.B:ℤ) ≤ l ∨ h ≤ y) →
      (lower R).hue ((lower R).h y v) = R.m.msg 0) →
    ∀ z ∈ beyond R P l h, ∀ u : Time, (start p.plan R.n:Time) < u → byStart R u →
      (lower R).present z u →
      (∀ w ∈ beyond R P l h, ∀ v < u, (lower R).present w v →
        (lower R).hue ((lower R).h w v) = R.m.msg 0) →
    InnerMembersThrough R u → SolidSource R u →
    (∃ j, Ten.shift z j (lower R).M.B ∉ beyond R P l h ∧ ∃ v < u,
      (lower R).present (Ten.shift z j (lower R).M.B) v ∧
      (lower R).hue ((lower R).h (Ten.shift z j (lower R).M.B) v) ≠ R.m.msg 0) →
    (lower R).hue ((lower R).h z u) = R.m.msg 0

def RimOnly {p : Design} {δ : ℝ} (R : Rise p δ) : Prop :=
  ∃ P : ℤ, (B p.plan.R R.n:ℤ) ≤ P ∧ 4*P ≤ Lift21.big p.plan R.n ∧ RimAt R P

/-- On the lower startup used by the original caller, it suffices to
exclude propagation from a wrong neighbor. The isolated case is proved. -/
theorem rim_iff_noFirst {p : Design} {δ : ℝ} (R : Rise p δ) (init : (lower R).startBirth)
    (big : 2*SelfOrg.cost ≤ p.plan.R) :
    RimOnly R ↔ NoFirst R := by
  constructor
  · rintro ⟨P,one,slim,rim⟩
    refine ⟨P,one,slim,?_⟩
    intro l h le width small strip old z at' u after date here past
    have funds : funded (lower R).s :=
      affordable ((show 400000000 ≤ 2*SelfOrg.cost by decide).trans big)
    have members : InnerMembersThrough R u := by
      intro o x b d near bu owner
      exact no_wrong_member R funds init small slim near (bu.trans date)
        (fun w hw v vb => past w hw v (vb.trans_le bu)) owner
    have arms : SolidSource R u := by
      intro y t near tu wrong
      exact solid_enters R funds init small slim date past near tu wrong
    by_contra bad
    exact bad (rim l h le width small strip old z at' u after date here past members arms
      (first_rim R init strip one at' after date here past bad))
  · rintro ⟨P,one,slim,none⟩
    refine ⟨P,one,slim,?_⟩
    intro l h le width small strip old z at' u after date here past _ _ _
    exact none l h le width small strip old z at' u after date here past

#print axioms rim_iff_noFirst
end
end Gacs.Paper.Frontier.Cradle.Splice
