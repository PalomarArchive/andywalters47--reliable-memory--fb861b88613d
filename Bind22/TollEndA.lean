module

public import Bind22.WallCause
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

/-! `wall_end_toll` with the date Z named. Either no loss comes after Z, or Z is a date at which the last pitch is lost;
in the second case, once the last pitch is a member again nothing is lost any more (`seal_end`). So after Z a stretch
without a loss that is long enough to fill the row is followed by no loss at all, which is `fast` of the count. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Front
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open scoped Classical
noncomputable section
variable {L R : ℤ} {h z₀ z₁ s s₁ E : ℝ} {M J : ℤ → ℝ → Prop} {D : ℤ → ℝ → ℝ → Prop} {Ev : Finset ℝ}
  {A : ℤ → ℝ → ℕ} {B C : ℤ → ℝ → Prop}

/-- What the date Z of the charge is: no loss after it, or the last pitch is lost at Z and its return ends all losses. -/
def EndDate (R : ℤ) (h s E : ℝ) (M : ℤ → ℝ → Prop) (D : ℤ → ℝ → ℝ → Prop) (Z : ℝ) : Prop :=
  (∀ n t w, D n t w → w+18000*h ≤ E → ¬Z < w) ∨
    (s ≤ Z ∧ (∃ t₁, D (R-1) t₁ Z) ∧ ¬M (R-1) Z ∧
      ∀ y, Z ≤ y → y+30*h ≤ E → M (R-1) y → ∀ n t w, D n t w → ¬y < w)

/-- The charge for the losses of a band at an end, with the date Z named. -/
theorem wall_end_toll' (W : World L R h z₀ z₁ M J D Ev) (G : Slow h s M D) (T : Ties L R s E M J)
    (F : Frame L R h s E M J D A B C)
    (F' : Frame (1-R) (1-L) h s E (fun m => M (-m)) (fun m => J (1-m)) (fun y => D (-y)) (fun m => A (-m))
      (fun m => C (-m)) (fun m => B (-m)))
    (X : EndCauses R h s E M J D A) (K : WallEnd L R h s E M J C) (LR : L < R) (size : R ≤ L+42)
    (low : z₀ ≤ s) (top : E ≤ z₁) : ∃ Z : ℝ, EndDate R h s E M D Z ∧ ∀ {n t w}, D n t w → w+18000*h ≤ E →
      (∀ u, s ≤ u → u < w → M n u) ∨
      (∃ m t' w', D m t' w' ∧ Paid s M A m w' ∧ w' ≤ w+11300*h ∧ w ≤ w'+22900*h) ∨
      (w ≤ Z+29000*h ∧ Z ≤ w+22700*h) := by
  have pos := W.pos
  let Bad (w : ℝ) : Prop := ∃ n t, D n t w ∧ ¬J n t ∧ R ≤ n+22 ∧ s+46*h ≤ t ∧ w+5900*h ≤ E
  have quiet {E' : ℝ} (EE : E' ≤ E) (none : ∀ w ≤ E', w+5900*h ≤ E → ¬Bad w) (room : E'+5900*h ≤ E) {n : ℤ} {t w : ℝ}
      (d : D n t w) (far : w+11400*h ≤ E') : (∀ u, s ≤ u → u < w → M n u) ∨
      (∃ m t' w', D m t' w' ∧ Paid s M A m w' ∧ w' ≤ w+11300*h ∧ w ≤ w'+22900*h) ∨
      ∃ z, w ≤ z+22900*h ∧ z ≤ w+11300*h ∧ ∀ y t' w', D y t' w' → ¬z < w' := by
    by_cases old : ∀ u, s ≤ u → u < w → M n u
    · exact .inl old
    push Not at old
    obtain ⟨o,so,ow,away⟩ := old
    have X' : Causes h s E' M J D A := by
      intro n o t w d so ow wE away
      refine (X d so ow (wE.trans EE) away).resolve_left fun thin => ?_
      have := G.late so ow d away
      have := (W.short d).2.1
      exact none w wE (by linarith) ⟨n,t,d,thin.1,thin.2,by linarith,by linarith⟩
    have H := F.half EE X'
    exact .inr (toll_paid W G (T.shorter EE) H (F'.half EE H.toCore.flip.cause) size low (EE.trans top) d so ow away far)
  by_cases bad : ∃ w, Bad w
  swap
  · push Not at bad
    have quiet' {n : ℤ} {t w : ℝ} (d : D n t w) (far : w+18000*h ≤ E) := quiet (E':=E-5900*h) (by linarith)
      (fun w _ _ => bad w) (by linarith) d (by linarith)
    by_cases ex : ∃ n t w z, D n t w ∧ z ≤ w+11300*h ∧ ∀ y t' w', D y t' w' → ¬z < w'
    · obtain ⟨n₀,t₀,w₀,Z,d₀,near₀,none⟩ := ex
      refine ⟨Z,.inl fun n t w d _ => none n t w d,fun {n t w} d far => (quiet' d far).imp_right (Or.imp_right ?_)⟩
      rintro ⟨z,-,zw,none'⟩
      have a := not_lt.mp (none _ _ _ d)
      have b := not_lt.mp (none' _ _ _ d₀)
      exact ⟨by linarith,by linarith⟩
    refine ⟨E,.inl fun n t w d far => by linarith,fun {n t w} d far => (quiet' d far).imp_right (Or.imp_right ?_)⟩
    rintro ⟨z,-,zw,none'⟩
    exact (ex ⟨n,t,w,z,d,zw,none'⟩).elim
  let Q := Ev.filter Bad
  have mem {w} (b : Bad w) : w ∈ Q := by
    obtain ⟨n,t,d,rest⟩ := id b
    exact Finset.mem_filter.mpr ⟨(W.short d).2.2.1,b⟩
  obtain ⟨β,hβ,least⟩ := Finset.exists_min_image Q id (bad.imp fun w b => mem b)
  obtain ⟨-,n₀,t₀,d₀,bare,short,late,room⟩ := Finset.mem_filter.mp hβ
  obtain ⟨Ln,nR⟩ := F.band d₀
  have t₀β := (W.short d₀).1
  have cap : ((R-1-n₀).toNat:ℝ)*(272*h) ≤ 21*(272*h) := by
    have : ((R-1-n₀).toNat:ℝ) ≤ 21 := by exact_mod_cast (show (R-1-n₀).toNat ≤ 21 by omega)
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have fate := crumble_end W G T F F' K low top (R-1-n₀).toNat (n:=n₀) (by omega) Ln short d₀ late bare (by linarith)
  have main (Z : ℝ) (lo : β ≤ Z) (hi : Z ≤ β+5712*h)
      (far' : ∀ {n : ℤ} {t w : ℝ}, D n t w → w+18000*h ≤ E → β+29000*h < w → (∀ u, s ≤ u → u < w → M n u) ∨
        (∃ m t' w', D m t' w' ∧ Paid s M A m w' ∧ w' ≤ w+11300*h ∧ w ≤ w'+22900*h)) :
      ∀ {n : ℤ} {t w : ℝ}, D n t w → w+18000*h ≤ E → (∀ u, s ≤ u → u < w → M n u) ∨
        (∃ m t' w', D m t' w' ∧ Paid s M A m w' ∧ w' ≤ w+11300*h ∧ w ≤ w'+22900*h) ∨
        (w ≤ Z+29000*h ∧ Z ≤ w+22700*h) := by
    intro n t w d far
    rcases lt_or_ge (w+11500*h) β with before|after
    · refine (quiet (E':=β-h) (by linarith) (fun w' a _ b => ?_) (by linarith) d (by linarith)).imp_right
        (Or.imp_right ?_)
      · have := least w' (mem b)
        simp only [id] at this
        linarith
      rintro ⟨z,-,zw,none⟩
      exact (none _ _ _ d₀ (by linarith)).elim
    rcases le_or_gt w (β+29000*h) with near₀|gone
    · exact .inr (.inr ⟨by linarith,by linarith⟩)
    rcases far' d far gone with g|g
    · exact .inl g
    exact .inr (.inl g)
  rcases fate with ⟨t₁,s₁,d₁,p,q⟩|⟨z,p,q,none⟩
  swap
  · exact ⟨z,.inl fun n t w d _ => none n t w d,main z p (by linarith) fun d _ gone =>
      (none _ _ _ d (by linarith)).elim⟩
  have dead := (W.short d₁).2.2.2
  have ss : s ≤ s₁ := by linarith
  refine ⟨s₁,.inr ⟨ss,⟨t₁,d₁⟩,dead,fun y sy yE m n t w d yw => ?_⟩,main s₁ p (by linarith) fun {n t w} d far gone => ?_⟩
  · obtain ⟨b,-,by',-,none⟩ := seal_end W G T F F' K low LR dead ss sy yE m
    exact none n t w d (by linarith)
  by_cases old : ∀ u, s ≤ u → u < w → M n u
  · exact .inl old
  push Not at old
  obtain ⟨o,so,ow,away⟩ := old
  have V := wall_gone W G T F F' K low top LR dead ss d₁
  rcases wall_toll W G V (F.shorter (by linarith)) (fun a b c e => X a b c (by linarith)) low (by linarith) size d so ow away
    (by linarith) with g|g
  · linarith
  exact .inr g

/-- `fast` of the count from the named date: if a stretch without a loss after Z makes the last pitch a member, the
first loss after x is not later than that stretch. -/
theorem fast_of_end {Z F : ℝ} {CentreLoss : ℝ → Prop} {ρ : ℝ → ℝ} (pos : 0 < h) (FE : F+18000*h ≤ E)
    (loss : ∀ w, CentreLoss w → ∃ n t, D n t w) (date : EndDate R h s E M D Z)
    (fill : ∀ x w, s ≤ x → Z+29000*h ≤ x → CentreLoss w → x < w → w ≤ F → (∀ w', CentreLoss w' → x < w' → w ≤ w') →
      x+ρ x*h < w → 0 ≤ ρ x ∧ M (R-1) (x+ρ x*h)) :
    ∀ x w, s ≤ x → Z+29000*h ≤ x → CentreLoss w → x < w → w ≤ F → (∀ w', CentreLoss w' → x < w' → w ≤ w') →
      w ≤ x+ρ x*h := by
  intro x w sx Zx lw xw wF least
  by_contra! lt
  obtain ⟨n,t,d⟩ := loss w lw
  rcases date with none|⟨-,-,-,shut⟩
  · exact none n t w d (by linarith) (by linarith)
  obtain ⟨ρ0,m⟩ := fill x w sx Zx lw xw wF least lt
  have := mul_nonneg ρ0 pos.le
  exact shut _ (by linarith) (by linarith) m n t w d lt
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

/-- `wall_right` with the date Z named. -/
theorem Urgent.toll_wall_right (hR : r.R = j.s.Q) (LR : r.L < r.R) (size : r.R ≤ r.L+42) (roomL : 22 ≤ r.L)
    (ties : Front.Ties (r.L:ℤ) (r.R:ℤ) (s:ℝ) (E:ℝ) e.WMem_w e.WTie_w) :
    ∃ Z : ℝ, Front.EndDate (r.R:ℤ) (j.s.high:ℝ) (s:ℝ) (E:ℝ) e.WMem_w (e.CentreLost r v T g) Z ∧
      ∀ {n t w}, e.CentreLost r v T g n t w → w+18000*j.s.high ≤ E →
      (∀ u, (s:ℝ) ≤ u → u < w → e.WMem_w n u) ∨
      (∃ m t' w', e.CentreLost r v T g m t' w' ∧ Front.Paid (s:ℝ) e.WMem_w e.Heft m w' ∧ w' ≤ w+11300*j.s.high ∧
        w ≤ w'+22900*j.s.high) ∨
      (w ≤ Z+29000*j.s.high ∧ Z ≤ w+22700*j.s.high) := by
  have gs' : g ≤ s := le_self_add.trans gs
  have ET' : E ≤ T := le_self_add.trans ET
  obtain ⟨Ev,W⟩ := q.wall_world_w f init big clear seen Td clean calm gd old
  exact Front.wall_end_toll' W (q.wall_slow_w f init big clear seen Td clean gd gs') ties
    (q.wall_frame_w f init big clear seen Td clean calm gd old lends gs ET)
    (q.wall_frame_flip_w f init big clear seen Td clean calm gd old lends gs ET)
    (q.wall_causes_right_w f init big clear seen Td clean calm gd old lends gs hR roomL ties)
    (q.wall_at_w f init big clear seen Td clean calm gd old lends gs ET hR) (by exact_mod_cast LR)
    (by exact_mod_cast size) (by exact_mod_cast gs') (by exact_mod_cast ET')

/-- `wall_left` with the date Z named, in mirrored coordinates: the last pitch 1-L-1 is our pitch L = 0. -/
theorem Urgent.toll_wall_left (hL : r.L = 0) (LR : r.L < r.R) (size : r.R ≤ r.L+42) (roomR : r.R+22 ≤ j.s.Q)
    (ties : Front.Ties (r.L:ℤ) (r.R:ℤ) (s:ℝ) (E:ℝ) e.WMem_w e.WTie_w) :
    ∃ Z : ℝ, Front.EndDate (1-(r.L:ℤ)) (j.s.high:ℝ) (s:ℝ) (E:ℝ) (fun m => e.WMem_w (-m))
        (fun y => e.CentreLost r v T g (-y)) Z ∧
      ∀ {n t w}, e.CentreLost r v T g (-n) t w → w+18000*j.s.high ≤ E →
      (∀ u, (s:ℝ) ≤ u → u < w → e.WMem_w (-n) u) ∨
      (∃ m t' w', e.CentreLost r v T g (-m) t' w' ∧ Front.Paid (s:ℝ) (fun m => e.WMem_w (-m)) (fun m => e.Heft (-m)) m w' ∧
        w' ≤ w+11300*j.s.high ∧ w ≤ w'+22900*j.s.high) ∨
      (w ≤ Z+29000*j.s.high ∧ Z ≤ w+22700*j.s.high) := by
  have gs' : g ≤ s := le_self_add.trans gs
  have ET' : E ≤ T := le_self_add.trans ET
  obtain ⟨Ev,W⟩ := q.wall_world_w f init big clear seen Td clean calm gd old
  have F := q.wall_frame_w f init big clear seen Td clean calm gd old lends gs ET
  have F' : Front.Frame (1-(1-(r.L:ℤ))) (1-(1-(r.R:ℤ))) (j.s.high:ℝ) (s:ℝ) (E:ℝ) (fun m => e.WMem_w (- -m))
      (fun m => e.WTie_w (1-(1-m))) (fun y => e.CentreLost r v T g (- -y)) (fun m => e.Heft (- -m))
      (fun m => e.WBorn_w r s E false (- -m)) (fun m => e.WBorn_w r s E true (- -m)) := by
    simpa only [sub_sub_cancel,neg_neg] using F
  exact Front.wall_end_toll' W.flip (q.wall_slow_w f init big clear seen Td clean gd gs').flip ties.flip
    (q.wall_frame_flip_w f init big clear seen Td clean calm gd old lends gs ET) F'
    (q.wall_causes_left_w f init big clear seen Td clean calm gd old lends gs hL roomR ties)
    (q.wall_at_flip_w f init big clear seen Td clean calm gd old lends gs ET hL) (by omega)
    (by omega) (by exact_mod_cast gs') (by exact_mod_cast ET')
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
