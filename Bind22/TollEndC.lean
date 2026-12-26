module

public import Bind22.EarlyFeedA
public import Bind22.TollEndB
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! Marks for a band at the wall whose last 22 pitches stand linked at the start: only the first losses at the pitches n
with n+23 ≤ R are marks, at most 20 of them. Every loss after s is near the date of a mark or near Z. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Front
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open scoped Classical
noncomputable section
variable {L R n : ℤ} {h s E Z F w : ℝ} {M : ℤ → ℝ → Prop} {A : ℤ → ℝ → ℕ} {D₀ : ℤ → ℝ → ℝ → Prop}

/-- The pitches outside the last 22 that have a first loss. -/
def stubMarks (L R : ℤ) (s : ℝ) (M : ℤ → ℝ → Prop) (D₀ : ℤ → ℝ → ℝ → Prop) : Finset ℤ :=
  (Finset.Ico L (R-22)).filter fun n => ∃ w, FirstAt s M D₀ n w

theorem stubMarks_card (size : R ≤ L+42) : (stubMarks L R s M D₀).card ≤ 20 := by
  refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
  rw [Int.card_Ico]
  omega

theorem FirstAt.stub_mark (band : ∀ {n t w}, D₀ n t w → L ≤ n ∧ n < R) (gone : ∀ {n t w}, D₀ n t w → ¬M n w)
    (a : FirstAt s M D₀ n w) (far : n+23 ≤ R) : n ∈ stubMarks L R s M D₀ ∧ markDate s M D₀ n = w := by
  obtain ⟨mem,eq⟩ := FirstAt.mark (M:=M) (D₀:=D₀) band gone a
  obtain ⟨t,d⟩ := a.1
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨(band d).1,by omega⟩,(Finset.mem_filter.mp mem).2⟩,eq⟩

/-- `near₀` of the count with the marks outside the last 22 pitches. -/
theorem stub_near (pos : 0 < h) (band : ∀ {n t w}, D₀ n t w → L ≤ n ∧ n < R)
    (gone : ∀ {n t w}, D₀ n t w → ¬M n w)
    (toll : ∀ {n t w}, D₀ n t w → w+18000*h ≤ E → (∀ u, s ≤ u → u < w → M n u) ∨
      (∃ m t' w', D₀ m t' w' ∧ Paid s M A m w' ∧ w' ≤ w+11300*h ∧ w ≤ w'+22900*h) ∨
      (w ≤ Z+29000*h ∧ Z ≤ w+22700*h))
    (stub : ∀ {n t w}, D₀ n t w → R ≤ n+22 → s < w → w+18000*h ≤ E → (∀ u, s ≤ u → u < w → M n u) →
      s+47*h < w ∧ w ≤ Z+5712*h ∧ Z ≤ w+5712*h) (FE : F+29300*h ≤ E) :
    ∀ w, (∃ n t, D₀ n t w) → s < w → w ≤ F →
      (∃ i ∈ stubMarks L R s M D₀, markDate s M D₀ i ≤ w+11300*h ∧ w ≤ markDate s M D₀ i+22900*h) ∨
      (w ≤ Z+29000*h ∧ Z ≤ w+22700*h) := by
  rintro w ⟨n,t,d⟩ sw wF
  rcases toll d (by linarith) with a|⟨m,t',w',d',paid,lo,hi⟩|c
  · rcases le_or_gt (n+23) R with far|near
    · obtain ⟨mem,eq⟩ := FirstAt.stub_mark (M:=M) (D₀:=D₀) band gone ⟨⟨t,d⟩,sw,a⟩ far
      exact .inl ⟨n,mem,by rw [eq]; linarith,by rw [eq]; linarith⟩
    obtain ⟨-,p,q⟩ := stub d (by omega) sw (by linarith) a
    exact .inr ⟨by linarith,by linarith⟩
  · obtain ⟨u,su,uw,-⟩ := paid.2
    rcases le_or_gt (m+23) R with far|near
    · obtain ⟨mem,eq⟩ := FirstAt.stub_mark (M:=M) (D₀:=D₀) band gone ⟨⟨t',d'⟩,su.trans_lt uw,paid.1⟩ far
      exact .inl ⟨m,mem,by rw [eq]; exact lo,by rw [eq]; exact hi⟩
    obtain ⟨-,p,q⟩ := stub d' (by omega) (su.trans_lt uw) (by linarith) paid.1
    exact .inr ⟨by linarith,by linarith⟩
  · exact .inr c

/-- A first loss is the date of a mark or lies in the window of Z: `own` of the count, once a worn loss is known to
be a first loss. -/
theorem stub_own (pos : 0 < h) (band : ∀ {n t w}, D₀ n t w → L ≤ n ∧ n < R)
    (gone : ∀ {n t w}, D₀ n t w → ¬M n w)
    (stub : ∀ {n t w}, D₀ n t w → R ≤ n+22 → s < w → w+18000*h ≤ E → (∀ u, s ≤ u → u < w → M n u) →
      s+47*h < w ∧ w ≤ Z+5712*h ∧ Z ≤ w+5712*h) (FE : F+18000*h ≤ E) (a : FirstAt s M D₀ n w) (wF : w ≤ F) :
    (∃ i ∈ stubMarks L R s M D₀, markDate s M D₀ i ≤ w ∧ w ≤ markDate s M D₀ i+22900*h) ∨
      (w ≤ Z+29000*h ∧ Z ≤ w+22700*h) := by
  rcases le_or_gt (n+23) R with far|near
  · obtain ⟨mem,eq⟩ := FirstAt.stub_mark (M:=M) (D₀:=D₀) band gone a far
    exact .inl ⟨n,mem,by rw [eq],by rw [eq]; linarith⟩
  obtain ⟨t,d⟩ := a.1
  obtain ⟨-,p,q⟩ := stub d (by omega) a.2.1 (by linarith) a.2.2
  exact .inr ⟨by linarith,by linarith⟩
end
end Gacs.Paper.Frontier.Front

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen Support
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k m n : ℕ} {a b c g o s t u v w x z E T : Time}
  {e : j.RecoveryWindow} {r : Rims j.s}
variable (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
  (clear : e.nearClear r) (seen : e.heldFlanks r c (dusk55 j v)) (Td : T ≤ dusk55 j v)
  (clean : j.Swept e.y r (eve_w j v) T)
  (calm : ∀ {k a t w}, r.L ≤ k → k < r.R → w ≤ T → ∀ h : e.Refill v k a t w, h.unforged)
  (gd : dawn j v+j.s.high ≤ g)
  (old : ∀ k t w, r.L ≤ k → k < r.R → g < w → w ≤ T → e.original v k w →
    PhysicalRead j.A (Seventeen.baseAt j.A e.y k) t w → ¬e.centreOrder k t)
  (lends : j.Lends) (gs : g+133*j.s.high ≤ s) (ET : E+40*j.s.high ≤ T)
include q f init big clear seen Td clean calm gd old lends gs ET

/-- `toll_wall_right` for a band whose last 22 pitches stand linked at s+47h. -/
theorem Urgent.stubbed_right (hR : r.R = j.s.Q) (LR : r.L < r.R) (size : r.R ≤ r.L+42) (roomL : 22 ≤ r.L)
    (ties : Front.Ties (r.L:ℤ) (r.R:ℤ) (s:ℝ) (E:ℝ) e.WMem_w e.WTie_w)
    (stub : Front.Stub (r.L:ℤ) (r.R:ℤ) (j.s.high:ℝ) (s:ℝ) e.WTie_w) :
    ∃ Z : ℝ, Front.EndDate (r.R:ℤ) (j.s.high:ℝ) (s:ℝ) (E:ℝ) e.WMem_w (e.CentreLost r v T g) Z ∧
      (∀ {n t w}, e.CentreLost r v T g n t w → w+18000*j.s.high ≤ E →
      (∀ u, (s:ℝ) ≤ u → u < w → e.WMem_w n u) ∨
      (∃ m t' w', e.CentreLost r v T g m t' w' ∧ Front.Paid (s:ℝ) e.WMem_w e.Heft m w' ∧ w' ≤ w+11300*j.s.high ∧
        w ≤ w'+22900*j.s.high) ∨
      (w ≤ Z+29000*j.s.high ∧ Z ≤ w+22700*j.s.high)) ∧
      ∀ {n t w}, e.CentreLost r v T g n t w → (r.R:ℤ) ≤ n+22 → (s:ℝ) < w → w+18000*j.s.high ≤ E →
        (∀ u, (s:ℝ) ≤ u → u < w → e.WMem_w n u) →
        (s:ℝ)+47*j.s.high < w ∧ w ≤ Z+5712*j.s.high ∧ Z ≤ w+5712*j.s.high := by
  have gs' : g ≤ s := le_self_add.trans gs
  have ET' : E ≤ T := le_self_add.trans ET
  obtain ⟨Ev,W⟩ := q.wall_world_w f init big clear seen Td clean calm gd old
  exact Front.wall_stub_toll W (q.wall_slow_w f init big clear seen Td clean gd gs') ties
    (q.wall_frame_w f init big clear seen Td clean calm gd old lends gs ET)
    (q.wall_frame_flip_w f init big clear seen Td clean calm gd old lends gs ET)
    (q.wall_causes_right_w f init big clear seen Td clean calm gd old lends gs hR roomL ties)
    (q.wall_at_w f init big clear seen Td clean calm gd old lends gs ET hR) (by exact_mod_cast LR)
    (by exact_mod_cast size) (by exact_mod_cast gs') (by exact_mod_cast ET') stub

/-- `toll_wall_left` for a band whose first 22 pitches stand linked at s+47h, in mirrored coordinates. -/
theorem Urgent.stubbed_left (hL : r.L = 0) (LR : r.L < r.R) (size : r.R ≤ r.L+42) (roomR : r.R+22 ≤ j.s.Q)
    (ties : Front.Ties (r.L:ℤ) (r.R:ℤ) (s:ℝ) (E:ℝ) e.WMem_w e.WTie_w)
    (stub : Front.Stub (1-(r.R:ℤ)) (1-(r.L:ℤ)) (j.s.high:ℝ) (s:ℝ) (fun m => e.WTie_w (1-m))) :
    ∃ Z : ℝ, Front.EndDate (1-(r.L:ℤ)) (j.s.high:ℝ) (s:ℝ) (E:ℝ) (fun m => e.WMem_w (-m))
        (fun y => e.CentreLost r v T g (-y)) Z ∧
      (∀ {n t w}, e.CentreLost r v T g (-n) t w → w+18000*j.s.high ≤ E →
      (∀ u, (s:ℝ) ≤ u → u < w → e.WMem_w (-n) u) ∨
      (∃ m t' w', e.CentreLost r v T g (-m) t' w' ∧ Front.Paid (s:ℝ) (fun m => e.WMem_w (-m)) (fun m => e.Heft (-m)) m w' ∧
        w' ≤ w+11300*j.s.high ∧ w ≤ w'+22900*j.s.high) ∨
      (w ≤ Z+29000*j.s.high ∧ Z ≤ w+22700*j.s.high)) ∧
      ∀ {n t w}, e.CentreLost r v T g (-n) t w → 1-(r.L:ℤ) ≤ n+22 → (s:ℝ) < w → w+18000*j.s.high ≤ E →
        (∀ u, (s:ℝ) ≤ u → u < w → e.WMem_w (-n) u) →
        (s:ℝ)+47*j.s.high < w ∧ w ≤ Z+5712*j.s.high ∧ Z ≤ w+5712*j.s.high := by
  have gs' : g ≤ s := le_self_add.trans gs
  have ET' : E ≤ T := le_self_add.trans ET
  obtain ⟨Ev,W⟩ := q.wall_world_w f init big clear seen Td clean calm gd old
  have F := q.wall_frame_w f init big clear seen Td clean calm gd old lends gs ET
  have F' : Front.Frame (1-(1-(r.L:ℤ))) (1-(1-(r.R:ℤ))) (j.s.high:ℝ) (s:ℝ) (E:ℝ) (fun m => e.WMem_w (- -m))
      (fun m => e.WTie_w (1-(1-m))) (fun y => e.CentreLost r v T g (- -y)) (fun m => e.Heft (- -m))
      (fun m => e.WBorn_w r s E false (- -m)) (fun m => e.WBorn_w r s E true (- -m)) := by
    simpa only [sub_sub_cancel,neg_neg] using F
  exact Front.wall_stub_toll W.flip (q.wall_slow_w f init big clear seen Td clean gd gs').flip ties.flip
    (q.wall_frame_flip_w f init big clear seen Td clean calm gd old lends gs ET) F'
    (q.wall_causes_left_w f init big clear seen Td clean calm gd old lends gs hL roomR ties)
    (q.wall_at_flip_w f init big clear seen Td clean calm gd old lends gs ET hL) (by omega)
    (by omega) (by exact_mod_cast gs') (by exact_mod_cast ET') stub
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
