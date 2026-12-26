module

public import Bind22.WallGift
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

/-! The band of an opening that may reach an end of the row is a `Front.Frame`, in both orientations. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen Support
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k m n : ℕ} {a b c g o s t u v w x z E T : Time}
  {e : j.RecoveryWindow} {r : Rims j.s} {dir side : Bool}

theorem kin_room_w (off : onward j.s k dir) : kinOf dir (k:ℤ) = ((Support.walk dir k 1:ℕ):ℤ) := by
  cases dir <;> simp only [onward,kinOf,Support.walk,Bool.false_eq_true,ite_false,ite_true] at off ⊢ <;> omega

theorem roomy_onward_w (room : roomy_w j.s k dir 22) : onward j.s k dir ∧ roomy_w j.s k dir 2 := by
  cases dir <;> simp only [onward,roomy_w,Bool.false_eq_true,ite_false,ite_true] at room ⊢ <;> omega

/-- The link beyond the donor, read off the band's links. -/
theorem rear_room_w (on : k < j.s.Q) (room : roomy_w j.s k dir 2) (h : e.WTie_w (rearOf dir k) (z:ℝ)) :
    j.contact (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) dir z := by
  cases dir
  · simp only [roomy_w,Bool.false_eq_true,ite_false] at room
    obtain ⟨n,rfl⟩ : ∃ n, k = n+2 := ⟨k-2,by omega⟩
    simp only [rearOf,Bool.false_eq_true,ite_false] at h
    rw [show ((n+2:ℕ):ℤ)-1 = (n:ℤ)+1 by push_cast; ring,wtie_iff_w (by omega)] at h
    exact joint_back.mp h.2.2
  simp only [roomy_w,ite_true] at room
  simp only [rearOf,ite_true] at h
  rw [show ((k:ℕ):ℤ)+2 = ((k+1:ℕ):ℤ)+1 by push_cast; ring,wtie_iff_w (by omega)] at h
  exact joint_contact.mp h.2.2

section
variable (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
  (clear : e.nearClear r) (seen : e.heldFlanks r c (dusk55 j v)) (Td : T ≤ dusk55 j v)
  (clean : j.Swept e.y r (eve_w j v) T)
  (calm : ∀ {k a t w}, r.L ≤ k → k < r.R → w ≤ T → ∀ h : e.Refill v k a t w, h.unforged)
  (gd : dawn j v+j.s.high ≤ g)
  (old : ∀ k t w, r.L ≤ k → k < r.R → g < w → w ≤ T → e.original v k w →
    PhysicalRead j.A (Seventeen.baseAt j.A e.y k) t w → ¬e.centreOrder k t)
  (lends : j.Lends) (gs : g+133*j.s.high ≤ s) (ET : E+40*j.s.high ≤ T)
include q f init big clear seen Td clean calm gd old lends gs ET

/-- The gift behind a birth of the band after s; the donor has 21 pitches of the row behind it. -/
theorem Urgent.wall_gift_at_w {y : ℤ} {x : ℝ} (Ly : (r.L:ℤ) ≤ y) (yR : y < r.R) (sx : (s:ℝ) < x) (xE : x ≤ E)
    (h : e.Born dir y x) : ∃ (k : ℕ) (u x' : Time), y = k ∧ x = x' ∧ r.L ≤ k ∧ k < r.R ∧ s < x' ∧ x' ≤ E ∧
      dawn j v ≤ u ∧ roomy_w j.s k dir 22 ∧ e.Gift v T k (Support.walk dir k 1) dir u x' := by
  have ins := r.inside
  obtain ⟨k,u,x',rfl,rfl,h⟩ := h
  have sx' : s < x' := by exact_mod_cast sx
  have xE' : x' ≤ E := by exact_mod_cast xE
  have on : k < j.s.Q := by omega
  have gx := gs.trans sx'.le
  have xT := xE'.trans (le_self_add.trans ET)
  have room := q.born_room_w f init big clear seen Td clean gd lends on gx xT h
  refine ⟨k,u,x',rfl,rfl,by omega,by omega,sx',xE',?_,room,
    q.wall_gift_w f init big clear seen Td clean calm gd old on (roomy_onward_w room).1 gx xT h⟩
  have : g+j.s.high ≤ u+j.s.high := by
    exact (le_trans (le_of_eq (by ring)) (stride (show (1:Time) ≤ 133 by norm_num) g)).trans (gx.trans h.short.le)
  exact le_self_add.trans (gd.trans (le_of_add_le_add_right this))

/-- Load facts. -/
theorem Urgent.wall_rise_w {y : ℤ} {x z : ℝ} (Ly : (r.L:ℤ) ≤ y) (yR : y < r.R) (sx : (s:ℝ) < x) (xz : x ≤ z)
    (zE : z ≤ E) (h : e.Born dir y x) (stay : ∀ u, x ≤ u → u ≤ z → e.WMem_w y u) :
    e.Heft y z = e.Heft (kinOf dir y) x+1 := by
  obtain ⟨k,u,x,rfl,rfl,kl,kr,sx',xE,du,room,G⟩ := q.wall_gift_at_w f init big clear seen Td clean calm gd old lends
    gs ET Ly yR sx (xz.trans zE) h
  have on : k < j.s.Q := kr.trans_le r.inside
  obtain ⟨z,rfl⟩ := real_date xz
  have xz' : x ≤ z := by exact_mod_cast xz
  have zE' : z ≤ E := by exact_mod_cast zE
  have ed := (le_self_add.trans ET).trans Td
  rw [kin_room_w (roomy_onward_w room).1,heft_eq,heft_eq]
  have h₁ := G.rises z xz' (zE'.trans ed)
    (fun y hy => (wmem_iff_w on).mp (stay y (by exact_mod_cast hy.1) (by exact_mod_cast hy.2)))
  have h₂ := G.keeps x G.first.le (xE.trans ed) (fun y hy => G.stands y hy.1 (hy.2.trans le_self_add)
    ((hy.2.trans xE).trans (le_self_add.trans ET)))
  exact h₁.trans (congrArg (·+1) h₂.symm)

theorem Urgent.wall_hold_w {y : ℤ} {x z : ℝ} (Ly : (r.L:ℤ) ≤ y) (yR : y < r.R) (sx : (s:ℝ) < x) (xz : x ≤ z)
    (zE : z ≤ E) (h : e.Born dir y x) (stay : ∀ u, x ≤ u → u ≤ z → e.WMem_w (kinOf dir y) u) :
    e.Heft (kinOf dir y) z = e.Heft (kinOf dir y) x := by
  obtain ⟨k,u,x,rfl,rfl,kl,kr,sx',xE,du,room,G⟩ := q.wall_gift_at_w f init big clear seen Td clean calm gd old lends
    gs ET Ly yR sx (xz.trans zE) h
  have on : k < j.s.Q := kr.trans_le r.inside
  have off := (roomy_onward_w room).1
  have on' := walk_on_w on off
  obtain ⟨z,rfl⟩ := real_date xz
  have xz' : x ≤ z := by exact_mod_cast xz
  have zE' : z ≤ E := by exact_mod_cast zE
  have ed := (le_self_add.trans ET).trans Td
  rw [kin_room_w off] at stay ⊢
  rw [heft_eq,heft_eq]
  have early : ∀ y ∈ Set.Icc u x, member j.A (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) y :=
    fun y hy => G.stands y hy.1 (hy.2.trans le_self_add) ((hy.2.trans xE).trans (le_self_add.trans ET))
  have h₁ := G.keeps z (G.first.le.trans xz') (zE'.trans ed) (fun y hy => by
    rcases le_total y x with g|g
    · exact early y ⟨hy.1,g⟩
    exact (wmem_iff_w on').mp (stay y (by exact_mod_cast g) (by exact_mod_cast hy.2)))
  exact h₁.trans (G.keeps x G.first.le (xE.trans ed) early).symm

/-- The donor stands for 30 dwells after the birth, linked to its child. -/
theorem Urgent.wall_firm_w {y : ℤ} {x : ℝ} (Ly : (r.L:ℤ) ≤ y) (yR : y < r.R) (sx : (s:ℝ) < x)
    (xE : x+30*j.s.high ≤ E) (h : e.Born dir y x) : e.WTie_w (tieOf dir y) x ∧
      ∃ u < x, ∀ z, u ≤ z → z ≤ x+30*j.s.high → e.WMem_w (kinOf dir y) z := by
  have hp : (0:ℝ) < j.s.high := by exact_mod_cast j.M.P.pos.trans_le j.M.P.ordered
  obtain ⟨k,u,x,eq,rfl,kl,kr,sx',xE',du,room,G⟩ := q.wall_gift_at_w f init big clear seen Td clean calm gd old lends
    gs ET Ly yR sx (by linarith) h
  have on : k < j.s.Q := kr.trans_le r.inside
  have off := (roomy_onward_w room).1
  have on' := walk_on_w on off
  have fin : x+30*j.s.high ≤ T := le_trans (by exact_mod_cast xE) (le_self_add.trans ET)
  obtain ⟨k',u',x',eq',ex,h⟩ := h
  subst eq
  obtain rfl : k = k' := by exact_mod_cast eq'
  obtain rfl : x = x' := by exact_mod_cast ex
  refine ⟨(wtie_of_w on).mpr ⟨h.held x ⟨le_rfl,le_rfl⟩,fun _ => ⟨G.stands x G.first.le le_self_add
    (le_self_add.trans fin),G.meet⟩⟩,u,by exact_mod_cast G.first,fun z uz zx => ?_⟩
  obtain ⟨z,rfl⟩ := real_date uz
  rw [kin_room_w off]
  have zx' : z ≤ x+30*j.s.high := by exact_mod_cast zx
  exact (wmem_iff_w on').mpr (G.stands z (by exact_mod_cast uz) zx' (zx'.trans fin))

/-- The loaded donor of a lost child is marked at every later date and does not outlive the loss by 267 dwells. -/
theorem Urgent.wall_fate_w {y : ℤ} {x w z : ℝ} (Ly : (r.L:ℤ) ≤ y) (yR : y < r.R) (sx : (s:ℝ) < x)
    (long : x+3*j.s.high ≤ w) (wz : w ≤ z) (zE : z ≤ E) (h : e.Born dir y x)
    (mate : ∀ u, x ≤ u → u ≤ z → e.WMem_w (kinOf dir y) u)
    (links : ∀ u, x ≤ u → u < w → (inner r dir y → e.WTie_w (rearOf dir y) u) ∧ e.WTie_w (tieOf dir y) u)
    (loads : ∀ u, x ≤ u → u < w → 0 < e.Heft (kinOf dir y) u ∧ e.Heft (kinOf dir y) u < e.Heft y u)
    (gone : ∀ u, w ≤ u → u ≤ z → ¬e.WTie_w (tieOf dir y) u) :
    (∀ (k : ℕ) (z' : Time), y = k → z = z' →
      (j.fields.repair (j.h (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) z')).decaying = true) ∧
      z < w+267*j.s.high := by
  have hp : (0:ℝ) < j.s.high := by exact_mod_cast j.M.P.pos.trans_le j.M.P.ordered
  obtain ⟨k,u,x,rfl,rfl,kl,kr,sx',xE,du,room,G⟩ := q.wall_gift_at_w f init big clear seen Td clean calm gd old lends
    gs ET Ly yR sx (by linarith) h
  have on : k < j.s.Q := kr.trans_le r.inside
  obtain ⟨off,room₂⟩ := roomy_onward_w room
  have on' := walk_on_w on off
  obtain ⟨w,rfl⟩ := real_date (g:=x) (z:=w) (by linarith)
  obtain ⟨z,rfl⟩ := real_date wz
  have long' : x+3*j.s.high ≤ w := by exact_mod_cast long
  have wz' : w ≤ z := by exact_mod_cast wz
  have zE' : z ≤ E := by exact_mod_cast zE
  have ET' : E ≤ T := le_self_add.trans ET
  have dx := du.trans G.first.le
  have wT := (wz'.trans zE').trans ET'
  rw [kin_room_w off] at mate loads
  have tie {y : Time} (h : y ∈ Set.Ico x w) := (wtie_of_w (e:=e) (side:=dir) (k:=k) on).mp
    (links y (by exact_mod_cast h.1) (by exact_mod_cast h.2)).2
  obtain ⟨hot,end'⟩ := q.wall_forsaken_w f init big clear seen Td clean on off G du long' wz' (zE'.trans ET')
    (fun y hy => (wmem_iff_w on').mp (mate y (by exact_mod_cast hy.1) (by exact_mod_cast hy.2)))
    (fun y hy => (tie hy).1) (fun y hy => by
      by_cases out : Support.walk dir k 1 < r.L ∨ r.R ≤ Support.walk dir k 1
      · exact q.wall_rear_w f clear seen Td kl kr room₂ (dx.trans hy.1) (hy.2.le.trans wT) out
      refine rear_room_w on room₂ ((links y (by exact_mod_cast hy.1) (by exact_mod_cast hy.2)).1 ?_)
      cases dir <;> simp only [inner,roomy_w,Support.walk,Bool.false_eq_true,ite_false,ite_true] at out room₂ ⊢ <;> omega)
    (fun y hy => ((tie hy).2 off).2) (fun y hy => by
      have := (loads y (by exact_mod_cast hy.1) (by exact_mod_cast hy.2)).1
      rwa [heft_eq] at this) (fun y hy => by
      have := (loads y (by exact_mod_cast hy.1) (by exact_mod_cast hy.2)).2
      rwa [heft_eq,heft_eq] at this)
    (fun y hy l => gone y (by exact_mod_cast hy.1) (by exact_mod_cast hy.2) ((wtie_of_w on).mpr
      ⟨l.1,fun _ => ⟨(wmem_iff_w on').mp (mate y (by exact_mod_cast (le_self_add.trans long').trans hy.1)
        (by exact_mod_cast hy.2)),l.2⟩⟩))
  refine ⟨fun k' z' h₁ h₂ => ?_,by exact_mod_cast end'⟩
  obtain rfl : k = k' := by exact_mod_cast h₁
  obtain rfl : z = z' := by exact_mod_cast h₂
  exact hot

/-- And it does not give again. -/
theorem Urgent.wall_barren_w {y : ℤ} {x w z : ℝ} (Ly : (r.L:ℤ) ≤ y) (yR : y < r.R) (sx : (s:ℝ) < x)
    (long : x+3*j.s.high ≤ w) (wz : w < z) (zE : z ≤ E) (h : e.Born dir y x)
    (mate : ∀ u, x ≤ u → u ≤ z → e.WMem_w (kinOf dir y) u)
    (links : ∀ u, x ≤ u → u < w → (inner r dir y → e.WTie_w (rearOf dir y) u) ∧ e.WTie_w (tieOf dir y) u)
    (loads : ∀ u, x ≤ u → u < w → 0 < e.Heft (kinOf dir y) u ∧ e.Heft (kinOf dir y) u < e.Heft y u)
    (gone : ∀ u, w ≤ u → u < z → ¬e.WTie_w (tieOf dir y) u) : ¬e.Born dir y z := by
  intro h'
  have hp : (0:ℝ) < j.s.high := by exact_mod_cast j.M.P.pos.trans_le j.M.P.ordered
  obtain ⟨k,u,z,rfl,rfl,kl,kr,sz,-,du,room,G⟩ := q.wall_gift_at_w f init big clear seen Td clean calm gd old lends
    gs ET Ly yR (by linarith) zE h'
  have on : k < j.s.Q := kr.trans_le r.inside
  have uz : (u:ℝ) < z := by exact_mod_cast G.first
  have zu : (z:ℝ) < u+j.s.high := by exact_mod_cast G.back
  have wu : w ≤ u := by
    by_contra! early
    have := ((wtie_of_w (e:=e) (side:=dir) (k:=k) on).mp (links u (by linarith) early).2).1
    exact G.empty u le_rfl G.first this
  have hot := (q.wall_fate_w f init big clear seen Td clean calm gd old lends gs ET Ly yR sx long wu (by linarith) h
    (fun y a b => mate y a (by linarith)) links loads (fun y a b => gone y a (by linarith))).1 k u rfl rfl
  exact Bool.noConfusion (G.free.symm.trans hot)

omit clear seen clean calm old lends in
/-- A band member that was away since s was born since. -/
theorem Urgent.wall_born_at_w {y : ℤ} {o z : ℝ} (Ly : (r.L:ℤ) ≤ y) (yR : y < r.R) (so : (s:ℝ) ≤ o) (oz : o ≤ z)
    (zE : z ≤ E) (gone : ¬e.WMem_w y o) (live : e.WMem_w y z) : ∃ x, o < x ∧ x ≤ z ∧ (∀ u, x ≤ u → u ≤ z → e.WMem_w y u) ∧
      (∀ u < x, ∃ y', u ≤ y' ∧ y' < x ∧ ¬e.WMem_w y y') ∧ (e.Born false y x ∨ e.Born true y x) := by
  have ins := r.inside
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, y = k := ⟨y.toNat,by omega⟩
  obtain ⟨o,rfl⟩ := real_date so
  obtain ⟨z,rfl⟩ := real_date oz
  have so' : s ≤ o := by exact_mod_cast so
  have oz' : o ≤ z := by exact_mod_cast oz
  have zE' : z ≤ E := by exact_mod_cast zE
  have zd := (zE'.trans (le_self_add.trans ET)).trans Td
  have on : k < j.s.Q := by omega
  have dO : dawn j v ≤ o := le_self_add.trans (gd.trans ((le_self_add.trans gs).trans so'))
  obtain ⟨dir,u,x,ox,xz,h,run,-,-⟩ := reborn f (q.early_tests on (zd.trans (dusk_room55 j v)))
    (q.old_young55 f init big on zd) ((wmem_iff_w on).mp live) ((stride (by norm_num) v).trans dO) oz'
    (fun m => gone ((wmem_iff_w on).mpr m))
  have latent := (h.born.issued (h.held x ⟨le_rfl,h.ordered⟩) (j.protocol f).heal).1
  refine ⟨x,by exact_mod_cast ox,by exact_mod_cast xz,fun y xy yz => ?_,fun y yx => ?_,?_⟩
  · obtain ⟨y,rfl⟩ := real_date xy
    exact (wmem_iff_w on).mpr (run.live y ⟨by exact_mod_cast xy,by exact_mod_cast yz⟩)
  · have ux : (u:ℝ) < x := by exact_mod_cast h.before
    obtain ⟨z',eq⟩ := real_date (g:=u) (z:=max y u) (le_max_right _ _)
    refine ⟨z',eq ▸ le_max_left _ _,eq ▸ max_lt yx ux,fun m => ?_⟩
    have m := (wmem_iff_w on).mp m
    have l₁ : (u:ℝ) ≤ z' := eq ▸ le_max_right _ _
    have l₂ : (z':ℝ) < x := eq ▸ max_lt yx ux
    unfold member at m
    rw [h.born.2.2.2 z' ⟨by exact_mod_cast l₁,by exact_mod_cast l₂⟩,latent] at m
    exact Kind.noConfusion m
  have start : Restored j.A (Seventeen.baseAt j.A e.y k) dir u x x :=
    ⟨h.before,h.short,h.started,h.born,le_rfl,fun y hy => h.held y ⟨hy.1,hy.2.trans xz⟩⟩
  cases dir
  · exact .inl ⟨k,u,x,rfl,rfl,start⟩
  exact .inr ⟨k,u,x,rfl,rfl,start⟩

omit f init big clear clean calm old lends in
/-- The pitches just outside the band, and those beyond the ends of the row, are there. -/
theorem Urgent.wall_beyond_w {y : ℤ} {z : ℝ} (off : y = r.L-1 ∨ y = r.R) (sz : (s:ℝ) ≤ z) (zE : z ≤ E) :
    e.WMem_w y z := by
  have le := r.le
  have ins := r.inside
  by_cases out : y = -1 ∨ y = j.s.Q
  · exact .inr out
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, y = k := ⟨y.toNat,by omega⟩
  obtain ⟨z,rfl⟩ := real_date sz
  have sz' : s ≤ z := by exact_mod_cast sz
  have zE' : z ≤ E := by exact_mod_cast zE
  exact .inl (mem_iff.mpr (q.held_outer seen (by omega) (by omega)
    ((le_self_add.trans gd).trans ((le_self_add.trans gs).trans sz')) ((zE'.trans (le_self_add.trans ET)).trans Td)))
end
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
