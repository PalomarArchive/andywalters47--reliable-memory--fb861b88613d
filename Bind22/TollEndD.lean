module

public import Bind22.TollEndC
public import Short22.WallSharp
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

/-! All that the count needs from a band at the wall whose last 22 pitches stand linked at the start, in one structure:
the date Z, the charge, the fate of the last 22 pitches, that they stand until the collapse, and the sharper charge after
it from `toll_right`. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Front
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open scoped Classical
noncomputable section
variable {L R : ℤ} {h z₀ z₁ s s₁ E : ℝ} {M J : ℤ → ℝ → Prop} {D : ℤ → ℝ → ℝ → Prop} {Ev : Finset ℝ}
  {A : ℤ → ℝ → ℕ} {B C : ℤ → ℝ → Prop}

/-- The facts on the losses of a band at the wall with a standing stub. -/
structure StubAccount (L R : ℤ) (h s E : ℝ) (M : ℤ → ℝ → Prop) (D : ℤ → ℝ → ℝ → Prop) (A : ℤ → ℝ → ℕ) (Z : ℝ) :
    Prop where
  date : EndDate R h s E M D Z
  toll : ∀ {n t w}, D n t w → w+18000*h ≤ E → (∀ u, s ≤ u → u < w → M n u) ∨
    (∃ m t' w', D m t' w' ∧ Paid s M A m w' ∧ w' ≤ w+11300*h ∧ w ≤ w'+22900*h) ∨
    (w ≤ Z+29000*h ∧ Z ≤ w+22700*h)
  /-- a first loss among the last 22 pitches is the collapse -/
  stub : ∀ {n t w}, D n t w → R ≤ n+22 → s < w → w+18000*h ≤ E → (∀ u, s ≤ u → u < w → M n u) →
    s+47*h < w ∧ w ≤ Z+5712*h ∧ Z ≤ w+5712*h
  /-- the last 22 pitches stand until the collapse -/
  stand : ∀ n, L ≤ n → n < R → R ≤ n+22 → ∀ u, s+47*h ≤ u → u+5712*h < Z → u+18000*h ≤ E → M n u
  /-- after the collapse a loss is close to the date of a mark -/
  after : ∀ {n t w}, D n t w → s < w → Z+29000*h < w → w+29300*h ≤ E →
    ∃ i ∈ stubMarks L R s M D, markDate s M D i ≤ w+11300*h ∧ w ≤ markDate s M D i+5400*h

theorem wall_stub_all (W : World L R h z₀ z₁ M J D Ev) (G : Slow h s M D) (T : Ties L R s E M J)
    (F : Frame L R h s E M J D A B C)
    (F' : Frame (1-R) (1-L) h s E (fun m => M (-m)) (fun m => J (1-m)) (fun y => D (-y)) (fun m => A (-m))
      (fun m => C (-m)) (fun m => B (-m)))
    (X : EndCauses R h s E M J D A) (K : WallEnd L R h s E M J C) (LR : L < R) (size : R ≤ L+42)
    (low : z₀ ≤ s) (top : E ≤ z₁) (stub : Stub L R h s J) : ∃ Z : ℝ, StubAccount L R h s E M D A Z := by
  have pos := W.pos
  obtain ⟨Z,date,toll,rest⟩ := wall_stub_core W G T F F' X K LR size low top stub
  have foot (n : ℤ) (Ln : L ≤ n) (nR : n < R) (near : R ≤ n+22) : M n (s+47*h) := by
    have here := (W.ends (stub (n+1) (by omega) (by omega) (by omega) (s+47*h) (by linarith) le_rfl)).1
    rwa [add_sub_cancel_right] at here
  have stubc {n : ℤ} {t w : ℝ} (d : D n t w) (near : R ≤ n+22) (sw : s < w) (far : w+18000*h ≤ E)
      (stay : ∀ u, s ≤ u → u < w → M n u) : s+47*h < w ∧ w ≤ Z+5712*h ∧ Z ≤ w+5712*h := by
    have late : s+47*h < w := by
      by_contra! g
      obtain ⟨Ln,nR⟩ := F.band d
      have := W.back Ln nR low sw.le g (by linarith) (stay s le_rfl sw) (W.short d).2.2.2 (foot n Ln nR near)
      linarith
    exact ⟨late,rest d near late far fun u a c => stay u (by linarith) c⟩
  have gone : ∀ {n : ℤ} {t w : ℝ}, D n t w → ¬M n w := fun d => (W.short d).2.2.2
  refine ⟨Z,date,toll,stubc,fun n Ln nR near u su uZ uE => ?_,fun {n t w} d sw Zw far => ?_⟩
  · by_contra no
    obtain ⟨t,w,d,a,c,keep⟩ := F.gone Ln nR (show s ≤ s+47*h by linarith) su (by linarith) (foot n Ln nR near) no
    have := (rest d near a (by linarith) keep).2
    linarith
  rcases date with none|⟨ss,⟨t₁,d₁⟩,dead,-⟩
  · exact (none n t w d (by linarith) (by linarith)).elim
  obtain ⟨Ln,nR⟩ := F.band d
  by_cases old : ∀ u, s ≤ u → u < w → M n u
  · rcases le_or_gt (n+23) R with far'|near
    · obtain ⟨mem,eq⟩ := FirstAt.stub_mark (M:=M) (D₀:=D) F.band gone ⟨⟨t,d⟩,sw,old⟩ far'
      exact ⟨n,mem,by rw [eq]; linarith,by rw [eq]; linarith⟩
    have := (stubc d (by omega) sw (by linarith) old).2.1
    linarith
  push Not at old
  obtain ⟨o,so,ow,away⟩ := old
  have V := wall_gone W G T F F' K low top LR dead ss d₁
  have cap : (((R-n).toNat:ℕ):ℝ) ≤ 42 := by exact_mod_cast (show (R-n).toNat ≤ 42 by omega)
  have cap' := mul_le_mul_of_nonneg_right cap (show (0:ℝ) ≤ 268*h by positivity)
  rcases toll_right W G V (F.shorter (by linarith)) (fun a b c e => X a b c (by linarith)) low (by linarith) size
      (R-n).toNat (by omega) d so ow away (by linarith) with early|⟨-,m,t',w',d',paid,p,q⟩|⟨m,t',w',d',paid,nm,p,q⟩
  · linarith
  · obtain ⟨u,su,uw,-⟩ := paid.2
    rcases le_or_gt (m+23) R with far'|near
    · obtain ⟨mem,eq⟩ := FirstAt.stub_mark (M:=M) (D₀:=D) F.band gone ⟨⟨t',d'⟩,su.trans_lt uw,paid.1⟩ far'
      exact ⟨m,mem,by rw [eq]; linarith,by rw [eq]; linarith⟩
    have := (stubc d' (by omega) (su.trans_lt uw) (by linarith) paid.1).2.1
    linarith
  obtain ⟨u,su,uw,-⟩ := paid.2
  obtain ⟨Lm,mR⟩ := F.band d'
  rcases le_or_gt (m+23) R with far'|near
  · obtain ⟨mem,eq⟩ := FirstAt.stub_mark (M:=M) (D₀:=D) F.band gone ⟨⟨t',d'⟩,su.trans_lt uw,paid.1⟩ far'
    have gap : (m:ℝ)-n ≤ 19 := by
      have : ((m-n:ℤ):ℝ) ≤ 19 := by exact_mod_cast (show m-n ≤ 19 by omega)
      push_cast at this
      exact this
    have := mul_le_mul_of_nonneg_right gap (show (0:ℝ) ≤ 268*h by positivity)
    exact ⟨m,mem,by rw [eq]; linarith,by rw [eq]; linarith⟩
  have := (stubc d' (by omega) (su.trans_lt uw) (by linarith) paid.1).2.1
  have gap : (m:ℝ)-n ≤ 41 := by
    have : ((m-n:ℤ):ℝ) ≤ 41 := by exact_mod_cast (show m-n ≤ 41 by omega)
    push_cast at this
    exact this
  have := mul_le_mul_of_nonneg_right gap (show (0:ℝ) ≤ 268*h by positivity)
  linarith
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

/-- All the facts on the losses of a band at the right end whose last 22 pitches stand linked at s+47h. -/
theorem Urgent.account_right (hR : r.R = j.s.Q) (LR : r.L < r.R) (size : r.R ≤ r.L+42) (roomL : 22 ≤ r.L)
    (ties : Front.Ties (r.L:ℤ) (r.R:ℤ) (s:ℝ) (E:ℝ) e.WMem_w e.WTie_w)
    (stub : Front.Stub (r.L:ℤ) (r.R:ℤ) (j.s.high:ℝ) (s:ℝ) e.WTie_w) :
    ∃ Z : ℝ, Front.StubAccount (r.L:ℤ) (r.R:ℤ) (j.s.high:ℝ) (s:ℝ) (E:ℝ) e.WMem_w (e.CentreLost r v T g) e.Heft Z := by
  have gs' : g ≤ s := le_self_add.trans gs
  have ET' : E ≤ T := le_self_add.trans ET
  obtain ⟨Ev,W⟩ := q.wall_world_w f init big clear seen Td clean calm gd old
  exact Front.wall_stub_all W (q.wall_slow_w f init big clear seen Td clean gd gs') ties
    (q.wall_frame_w f init big clear seen Td clean calm gd old lends gs ET)
    (q.wall_frame_flip_w f init big clear seen Td clean calm gd old lends gs ET)
    (q.wall_causes_right_w f init big clear seen Td clean calm gd old lends gs hR roomL ties)
    (q.wall_at_w f init big clear seen Td clean calm gd old lends gs ET hR) (by exact_mod_cast LR)
    (by exact_mod_cast size) (by exact_mod_cast gs') (by exact_mod_cast ET') stub

/-- The same at the left end, in mirrored coordinates. -/
theorem Urgent.account_left (hL : r.L = 0) (LR : r.L < r.R) (size : r.R ≤ r.L+42) (roomR : r.R+22 ≤ j.s.Q)
    (ties : Front.Ties (r.L:ℤ) (r.R:ℤ) (s:ℝ) (E:ℝ) e.WMem_w e.WTie_w)
    (stub : Front.Stub (1-(r.R:ℤ)) (1-(r.L:ℤ)) (j.s.high:ℝ) (s:ℝ) (fun m => e.WTie_w (1-m))) :
    ∃ Z : ℝ, Front.StubAccount (1-(r.R:ℤ)) (1-(r.L:ℤ)) (j.s.high:ℝ) (s:ℝ) (E:ℝ) (fun m => e.WMem_w (-m))
      (fun y => e.CentreLost r v T g (-y)) (fun m => e.Heft (-m)) Z := by
  have gs' : g ≤ s := le_self_add.trans gs
  have ET' : E ≤ T := le_self_add.trans ET
  obtain ⟨Ev,W⟩ := q.wall_world_w f init big clear seen Td clean calm gd old
  have F := q.wall_frame_w f init big clear seen Td clean calm gd old lends gs ET
  have F' : Front.Frame (1-(1-(r.L:ℤ))) (1-(1-(r.R:ℤ))) (j.s.high:ℝ) (s:ℝ) (E:ℝ) (fun m => e.WMem_w (- -m))
      (fun m => e.WTie_w (1-(1-m))) (fun y => e.CentreLost r v T g (- -y)) (fun m => e.Heft (- -m))
      (fun m => e.WBorn_w r s E false (- -m)) (fun m => e.WBorn_w r s E true (- -m)) := by
    simpa only [sub_sub_cancel,neg_neg] using F
  exact Front.wall_stub_all W.flip (q.wall_slow_w f init big clear seen Td clean gd gs').flip ties.flip
    (q.wall_frame_flip_w f init big clear seen Td clean calm gd old lends gs ET) F'
    (q.wall_causes_left_w f init big clear seen Td clean calm gd old lends gs hL roomR ties)
    (q.wall_at_flip_w f init big clear seen Td clean calm gd old lends gs ET hL) (by omega)
    (by omega) (by exact_mod_cast gs') (by exact_mod_cast ET') stub
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
