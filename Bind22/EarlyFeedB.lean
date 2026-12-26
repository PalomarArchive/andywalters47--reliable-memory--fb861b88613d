module

public import Bind22.EarlyFeedA
public import Bind22.FeedApart
public import Bind22.FeedFirst
public import Bind22.FeedRefill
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

/-! The inputs of `Front.quiet_before` for a band at a wall, from `wall_right` and `wall_left`: `first`, `near₀`, `own`,
`few` and `apart`. `late`, `fast`, the count of the marks and `room` stay hypotheses. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen Support
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k m n : ℕ} {a b c g o s t u v w z E T F : Time}
  {e : j.RecoveryWindow} {r : Rims j.s}

/-- A real date at which the band has a loss after g. -/
def lostDate (e : j.RecoveryWindow) (r : Rims j.s) (v T g : Time) (x : ℝ) : Prop :=
  ∃ o : Time, (o:ℝ) = x ∧ ∃ k t, e.CentreLoss r v T k t o ∧ g < o

theorem lost_right {x : ℝ} : (∃ n t, e.CentreLost r v T g n t x) ↔ e.lostDate r v T g x := by
  constructor
  · rintro ⟨n,t,k,t',w',rfl,rfl,rfl,h,gw⟩
    exact ⟨w',rfl,k,t',h,gw⟩
  rintro ⟨o,rfl,k,t,h,gw⟩
  exact ⟨k,t,k,t,o,rfl,rfl,rfl,h,gw⟩

theorem lost_left {x : ℝ} : (∃ n t, e.CentreLost r v T g (-n) t x) ↔ e.lostDate r v T g x := by
  constructor
  · rintro ⟨n,t,k,t',w',-,rfl,rfl,h,gw⟩
    exact ⟨w',rfl,k,t',h,gw⟩
  rintro ⟨o,rfl,k,t,h,gw⟩
  exact ⟨-(k:ℤ),t,k,t,o,neg_neg _,rfl,rfl,h,gw⟩

/-- The date of a loss is a switch of its site. -/
theorem CentreLoss.switch (h : e.CentreLoss r v T k t w) : switch j.A.h (Seventeen.baseAt j.A e.y k) w :=
  Or.inr ⟨j.A.h (Seventeen.baseAt j.A e.y k) t,⟨t,h.act.before,fun u x y => h.act.held u x.le y⟩,fun eq =>
    h.gone (by unfold member; rw [eq]; exact h.live)⟩

/-- `first`: if the band has a loss after x and up to F, it has a first one. -/
theorem first_date (e : j.RecoveryWindow) (r : Rims j.s) (v T g : Time) (F : ℝ) :
    ∀ x : ℝ, (∃ w, e.lostDate r v T g w ∧ x < w ∧ w ≤ F) →
      ∃ w, e.lostDate r v T g w ∧ x < w ∧ w ≤ F ∧ ∀ w', e.lostDate r v T g w' → x < w' → w ≤ w' := by
  rintro x ⟨_,⟨o₀,rfl,l₀⟩,s₀,t₀⟩
  let t : Time := F.toNNReal
  have top : F ≤ (t:ℝ) := Real.le_coe_toNNReal F
  let S : Set Time := {o | o ≤ t ∧ (∃ k t, e.CentreLoss r v T k t o ∧ g < o) ∧ x < (o:ℝ) ∧ (o:ℝ) ≤ F}
  have fin : S.Finite := by
    refine ((Finset.Ico r.L r.R).finite_toSet.biUnion (fun k _ =>
      j.ground.regular.finite (Seventeen.baseAt j.A e.y k) t)).subset ?_
    rintro w ⟨hw,⟨k,t',h,_⟩,_⟩
    exact Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨h.lo,h.hi⟩)) ⟨hw,h.switch⟩
  obtain ⟨o,⟨_,lo,so,oT⟩,least⟩ := Set.exists_min_image S id fin ⟨o₀,real_le.mpr (t₀.trans top),l₀,s₀,t₀⟩
  refine ⟨o,⟨o,rfl,lo⟩,so,oT,?_⟩
  rintro _ ⟨o',rfl,l'⟩ s'
  by_contra! lt
  exact absurd (least o' ⟨real_le.mpr ((lt.le.trans oT).trans top),l',s',lt.le.trans oT⟩)
    (not_le.mpr (real_lt.mpr lt))

section
variable (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
  (clear : e.nearClear r) (seen : e.heldFlanks r c (dusk55 j v)) (Td : T ≤ dusk55 j v)
  (clean : j.Swept e.y r (eve_w j v) T)
  (calm : ∀ {k a t w}, r.L ≤ k → k < r.R → w ≤ T → ∀ h : e.Refill v k a t w, h.unforged)
  (gd : dawn j v+j.s.high ≤ g)
  (old : ∀ k t w, r.L ≤ k → k < r.R → g < w → w ≤ T → e.original v k w →
    PhysicalRead j.A (Seventeen.baseAt j.A e.y k) t w → ¬e.centreOrder k t)
  (lends : j.Lends) (gs : g+133*j.s.high ≤ s) (ET : E+40*j.s.high ≤ T)

include q f init big Td gd old gs in
/-- `own`: a worn date with a full row before it is the loss of a pitch that kept its member since dawn. -/
theorem Urgent.worn_first {x : ℝ} (worn : e.wornReal r v x) (sx : (s:ℝ) < x) (xT : x ≤ (T:ℝ)) :
    ∃ o : Time, (o:ℝ) = x ∧ ∃ k t, e.CentreLoss r v T k t o ∧ g < o ∧
      ∀ u, dawn j v ≤ u → u < o → member j.A (Seventeen.baseAt j.A e.y k) u := by
  obtain ⟨o,rfl,s',g',c',b',k,wa,-⟩ := worn
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have so : s < o := real_lt.mpr sx
  have oT : o ≤ T := real_le.mpr xT
  have ds : dawn j v+j.s.high ≤ s := gd.trans (le_self_add.trans gs)
  have dw : dawn j v < o := lt_of_le_of_lt (le_self_add.trans ds) so
  have gw : g < o := lt_of_le_of_lt (le_self_add.trans gs) so
  have hw : o ≤ v+60000000*j.s.high := oT.trans (Td.trans (dusk_room55 j v))
  have on : k < j.s.Q := wa.worn.hi.trans_le r.inside
  have fd : e.falls k (dawn j v) o := wa.falls.from dw
  have gb : g' ≤ b' := by rw [←wa.worn.mark]; exact le_self_add
  have short : g' ≤ dawn j v+((3090000:ℕ):Time)*j.s.high := by
    refine (gb.trans (wa.worn.read.le.trans (oT.trans Td))).trans ?_
    unfold dusk55 dawn
    rw [add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have orig := q.worn_original f init big hw fd wa.worn short
  obtain ⟨sw,gone,c₀,dc₀,cw₀,old'⟩ := fd
  have rows := span_rows (u:=v+45490*j.s.high) q.hit q.room le_self_add hw
  have ps : purged j.A (v+45490*j.s.high) = v+51190*j.s.high := by
    change v+45490*j.s.high+5700*j.s.high = _; ring
  have safe := rows k on
  rw [ps] at safe
  obtain ⟨t,act,mem⟩ := outgoing cw₀ (safe.check (.inl rfl) ((dawn_late j v).trans dw.le) le_rfl) sw old'
  have start : dawn j v ≤ t :=
    le_of_add_le_add_right (a:=j.s.high) (ds.trans (so.le.trans act.short.le))
  exact ⟨o,rfl,k,t,⟨wa.worn.lo,wa.worn.hi,act,mem,gone,start,oT,
    old k t o wa.worn.lo wa.worn.hi gw oT orig act⟩,gw,fun u du uo => orig.2.2.2 u ⟨du,uo⟩⟩

include q f init big clear seen Td clean calm gd old lends gs ET

/-- The quiet stretch of a band at the right end of the row. Open inputs: the count of the marks, `late`, `fast` and
`room`. -/
theorem Urgent.feed_right {N Far : ℕ} (hR : r.R = j.s.Q) (LR : r.L < r.R) (size : r.R ≤ r.L+42) (roomL : 22 ≤ r.L)
    (ties : Front.Ties (r.L:ℤ) (r.R:ℤ) (s:ℝ) (E:ℝ) e.WMem_w e.WTie_w)
    (FE : F+18000*j.s.high ≤ E) (span : F ≤ s+3050000*j.s.high)
    (count : (Front.marks (r.L:ℤ) (r.R:ℤ) (s:ℝ) e.WMem_w (e.CentreLost r v T g)).card ≤ N) (N19 : N ≤ 19)
    (late : ∀ Z x w : ℝ, (s:ℝ) ≤ x → x+22700*j.s.high < Z → e.lostDate r v T g w → x < w → w ≤ F →
      (∀ w', e.lostDate r v T g w' → x < w' → w ≤ w') →
      x+(Front.seat N ((Front.marks (r.L:ℤ) (r.R:ℤ) (s:ℝ) e.WMem_w (e.CentreLost r v T g)).filter
        (x < Front.markDate (s:ℝ) e.WMem_w (e.CentreLost r v T g) ·)).card:ℝ)*j.s.high < w → e.wornReal r v w)
    (fast : ∀ Z : ℝ, (∀ {n t w}, e.CentreLost r v T g n t w → w+18000*j.s.high ≤ E →
        (∀ u, (s:ℝ) ≤ u → u < w → e.WMem_w n u) ∨
        (∃ m t' w', e.CentreLost r v T g m t' w' ∧ Front.Paid (s:ℝ) e.WMem_w e.Heft m w' ∧ w' ≤ w+11300*j.s.high ∧
          w ≤ w'+22900*j.s.high) ∨ (w ≤ Z+29000*j.s.high ∧ Z ≤ w+22700*j.s.high)) →
      ∀ x w : ℝ, (s:ℝ) ≤ x → Z+29000*j.s.high ≤ x → e.lostDate r v T g w → x < w → w ≤ F →
      (∀ w', e.lostDate r v T g w' → x < w' → w ≤ w') →
      w ≤ x+(Front.refit N Far ((Front.marks (r.L:ℤ) (r.R:ℤ) (s:ℝ) e.WMem_w (e.CentreLost r v T g)).filter
        (x < Front.markDate (s:ℝ) e.WMem_w (e.CentreLost r v T g) ·)).card:ℝ)*j.s.high)
    (room : (s:ℝ)+(Front.due N Far N 0:ℝ)*j.s.high ≤ F) :
    ∃ x : ℝ, (s:ℝ) ≤ x ∧ x+276100*j.s.high ≤ F ∧ ∀ w, e.lostDate r v T g w → x < w → x+276100*j.s.high < w := by
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have rpos : (0:ℝ) < j.s.high := NNReal.coe_pos.mpr pos
  obtain ⟨Z,toll⟩ := q.wall_right f init big clear seen Td clean calm gd old lends gs ET hR LR size roomL ties
  have FE' : (F:ℝ)+18000*j.s.high ≤ E := by exact_mod_cast real_le.mp FE
  have FT : F ≤ T := (le_self_add.trans FE).trans (le_self_add.trans ET)
  have FT' : (F:ℝ) ≤ T := real_le.mp FT
  have ds : dawn j v ≤ s := le_self_add.trans (gd.trans (le_self_add.trans gs))
  have band : ∀ {n : ℤ} {t w : ℝ}, e.CentreLost r v T g n t w → (r.L:ℤ) ≤ n ∧ n < (r.R:ℤ) := by
    rintro _ _ _ ⟨k,t,w,rfl,rfl,rfl,h,-⟩
    exact ⟨by exact_mod_cast h.lo,by exact_mod_cast h.hi⟩
  have gone : ∀ {n : ℤ} {t w : ℝ}, e.CentreLost r v T g n t w → ¬e.WMem_w n w := by
    rintro _ _ _ ⟨k,t,w,rfl,rfl,rfl,h,-⟩ mem
    exact h.gone ((wmem_iff_w (h.hi.trans_le r.inside)).mp mem)
  have res := Front.feed_quiet (L:=(r.L:ℤ)) (R:=(r.R:ℤ)) (M:=e.WMem_w) (A:=e.Heft) (D₀:=e.CentreLost r v T g) (N:=N)
    (Far:=Far) (Worn:=e.wornReal r v) (F:=(F:ℝ)) rpos band gone toll FE'
    (by simp only [lost_right]; exact first_date e r v T g F) count N19
    (by simp only [lost_right]; exact late Z)
    (by
      intro w ww sw wF
      obtain ⟨o,rfl,k,t,h,gw,mem⟩ := q.worn_first f init big Td gd old gs ww sw (wF.trans FT')
      refine ⟨(k:ℤ),⟨(t:ℝ),k,t,o,rfl,rfl,rfl,h,gw⟩,sw,fun u su uo => ?_⟩
      obtain ⟨u,rfl⟩ := real_date su
      exact (wmem_iff_w (h.hi.trans_le r.inside)).mpr (mem u (ds.trans (real_le.mpr su)) (real_lt.mpr uo)))
    (q.worn_few f init big clear (.inr hR) seen (dusk_room55 j v) (real_le.mp (FT.trans Td))
      (by exact_mod_cast real_le.mp span))
    (q.worn_apart f init big clear (.inr hR) seen (dusk_room55 j v) (real_le.mp (FT.trans Td)))
    (by simp only [lost_right]; exact fast Z toll) room
  simpa only [lost_right] using res

/-- The quiet stretch of a band at the left end of the row; the marks are counted in the mirrored coordinates of
`wall_left`. -/
theorem Urgent.feed_left {N Far : ℕ} (hL : r.L = 0) (LR : r.L < r.R) (size : r.R ≤ r.L+42) (roomR : r.R+22 ≤ j.s.Q)
    (ties : Front.Ties (r.L:ℤ) (r.R:ℤ) (s:ℝ) (E:ℝ) e.WMem_w e.WTie_w)
    (FE : F+18000*j.s.high ≤ E) (span : F ≤ s+3050000*j.s.high)
    (count : (Front.marks (1-(r.R:ℤ)) (1-(r.L:ℤ)) (s:ℝ) (fun m => e.WMem_w (-m))
      (fun n => e.CentreLost r v T g (-n))).card ≤ N) (N19 : N ≤ 19)
    (late : ∀ Z x w : ℝ, (s:ℝ) ≤ x → x+22700*j.s.high < Z → e.lostDate r v T g w → x < w → w ≤ F →
      (∀ w', e.lostDate r v T g w' → x < w' → w ≤ w') →
      x+(Front.seat N ((Front.marks (1-(r.R:ℤ)) (1-(r.L:ℤ)) (s:ℝ) (fun m => e.WMem_w (-m))
        (fun n => e.CentreLost r v T g (-n))).filter
        (x < Front.markDate (s:ℝ) (fun m => e.WMem_w (-m)) (fun n => e.CentreLost r v T g (-n)) ·)).card:ℝ)*j.s.high < w →
      e.wornReal r v w)
    (fast : ∀ Z : ℝ, (∀ {n t w}, e.CentreLost r v T g (-n) t w → w+18000*j.s.high ≤ E →
        (∀ u, (s:ℝ) ≤ u → u < w → e.WMem_w (-n) u) ∨
        (∃ m t' w', e.CentreLost r v T g (-m) t' w' ∧
          Front.Paid (s:ℝ) (fun m => e.WMem_w (-m)) (fun m => e.Heft (-m)) m w' ∧ w' ≤ w+11300*j.s.high ∧
          w ≤ w'+22900*j.s.high) ∨ (w ≤ Z+29000*j.s.high ∧ Z ≤ w+22700*j.s.high)) →
      ∀ x w : ℝ, (s:ℝ) ≤ x → Z+29000*j.s.high ≤ x → e.lostDate r v T g w → x < w → w ≤ F →
      (∀ w', e.lostDate r v T g w' → x < w' → w ≤ w') →
      w ≤ x+(Front.refit N Far ((Front.marks (1-(r.R:ℤ)) (1-(r.L:ℤ)) (s:ℝ) (fun m => e.WMem_w (-m))
        (fun n => e.CentreLost r v T g (-n))).filter
        (x < Front.markDate (s:ℝ) (fun m => e.WMem_w (-m)) (fun n => e.CentreLost r v T g (-n)) ·)).card:ℝ)*j.s.high)
    (room : (s:ℝ)+(Front.due N Far N 0:ℝ)*j.s.high ≤ F) :
    ∃ x : ℝ, (s:ℝ) ≤ x ∧ x+276100*j.s.high ≤ F ∧ ∀ w, e.lostDate r v T g w → x < w → x+276100*j.s.high < w := by
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have rpos : (0:ℝ) < j.s.high := NNReal.coe_pos.mpr pos
  obtain ⟨Z,toll⟩ := q.wall_left f init big clear seen Td clean calm gd old lends gs ET hL LR size roomR ties
  have FE' : (F:ℝ)+18000*j.s.high ≤ E := by exact_mod_cast real_le.mp FE
  have FT : F ≤ T := (le_self_add.trans FE).trans (le_self_add.trans ET)
  have FT' : (F:ℝ) ≤ T := real_le.mp FT
  have ds : dawn j v ≤ s := le_self_add.trans (gd.trans (le_self_add.trans gs))
  have band : ∀ {n : ℤ} {t w : ℝ}, e.CentreLost r v T g (-n) t w → 1-(r.R:ℤ) ≤ n ∧ n < 1-(r.L:ℤ) := by
    rintro n _ _ ⟨k,t,w,eq,rfl,rfl,h,-⟩
    have lo := h.lo
    have hi := h.hi
    omega
  have gone : ∀ {n : ℤ} {t w : ℝ}, e.CentreLost r v T g (-n) t w → ¬e.WMem_w (-n) w := by
    rintro n _ _ ⟨k,t,w,eq,rfl,rfl,h,-⟩ mem
    rw [eq] at mem
    exact h.gone ((wmem_iff_w (h.hi.trans_le r.inside)).mp mem)
  have res := Front.feed_quiet (L:=1-(r.R:ℤ)) (R:=1-(r.L:ℤ)) (M:=fun m => e.WMem_w (-m)) (A:=fun m => e.Heft (-m))
    (D₀:=fun n => e.CentreLost r v T g (-n)) (N:=N) (Far:=Far) (Worn:=e.wornReal r v) (F:=(F:ℝ)) rpos band gone toll FE'
    (by simp only [lost_left]; exact first_date e r v T g F) count N19
    (by simp only [lost_left]; exact late Z)
    (by
      intro w ww sw wF
      obtain ⟨o,rfl,k,t,h,gw,mem⟩ := q.worn_first f init big Td gd old gs ww sw (wF.trans FT')
      refine ⟨-(k:ℤ),⟨(t:ℝ),k,t,o,neg_neg _,rfl,rfl,h,gw⟩,sw,fun u su uo => ?_⟩
      obtain ⟨u,rfl⟩ := real_date su
      show e.WMem_w (- -(k:ℤ)) u
      rw [neg_neg]
      exact (wmem_iff_w (h.hi.trans_le r.inside)).mpr (mem u (ds.trans (real_le.mpr su)) (real_lt.mpr uo)))
    (q.worn_few f init big clear (.inl hL) seen (dusk_room55 j v) (real_le.mp (FT.trans Td))
      (by exact_mod_cast real_le.mp span))
    (q.worn_apart f init big clear (.inl hL) seen (dusk_room55 j v) (real_le.mp (FT.trans Td)))
    (by simp only [lost_left]; exact fast Z toll) room
  simpa only [lost_left] using res
end
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
