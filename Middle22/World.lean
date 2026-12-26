module

public import Middle22.Span
public import Mine.TracesFirm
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

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k m n : ℕ} {a b c g o s t u v w z E T : Time}
  {e : j.RecoveryWindow} {r : Rims j.s}

def CentreLost (e : j.RecoveryWindow) (r : Rims j.s) (v T g : Time) (y : ℤ) (t w : ℝ) : Prop :=
  ∃ (k : ℕ) (t' w' : Time), y = k ∧ t = t' ∧ w = w' ∧ e.CentreLoss r v T k t' w' ∧ g < w'

section
variable (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
  (lane : e.Bay r) (seen : e.planted r c (dusk55 j v)) (Td : T ≤ dusk55 j v) (gd : dawn j v+j.s.high ≤ g)
  (old : ∀ k t w, r.L ≤ k → k < r.R → g < w → w ≤ T → e.original v k w →
    PhysicalRead j.A (Seventeen.baseAt j.A e.y k) t w → ¬e.centreOrder k t)
include q f init big lane seen Td gd old

theorem Urgent.world55 : ∃ Ev : Finset ℝ,
    Front.World (r.L:ℤ) (r.R:ℤ) (j.s.high:ℝ) (g:ℝ) (T:ℝ) e.Mem e.Tie (e.CentreLost r v T g) Ev := by
  have ll := lane.l
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have fin (k : ℕ) := j.ground.regular.finite (Seventeen.baseAt j.A e.y k) T
  let Ev : Finset ℝ := (Finset.Ico r.L r.R).biUnion fun k => (fin k).toFinset.image (fun w : Time => (w:ℝ))
  have inEv {k : ℕ} {w : Time} (kl : r.L ≤ k) (kr : k < r.R) (hw : w ≤ T)
      (sw : switch j.A.h (Seventeen.baseAt j.A e.y k) w) : (w:ℝ) ∈ Ev := by
    refine Finset.mem_biUnion.mpr ⟨k,Finset.mem_Ico.mpr ⟨kl,kr⟩,Finset.mem_image.mpr ⟨w,?_,rfl⟩⟩
    exact (fin k).mem_toFinset.mpr ⟨hw,sw⟩
  have back {t : Time} {z : ℝ} {k w} (h : e.CentreLoss r v T k t w) (near₀ : (t:ℝ)-46*j.s.high ≤ z) :
      ∃ z' : Time, z = z' ∧ t ≤ z'+46*j.s.high := by
    have start : (v:ℝ)+51200*j.s.high ≤ t := by exact_mod_cast h.start
    have hp : (0:ℝ) < j.s.high := by exact_mod_cast pos
    obtain ⟨z',rfl⟩ := real_date (g:=v) (z:=z) (by linarith)
    refine ⟨z',rfl,?_⟩
    have : (t:ℝ) ≤ z'+46*j.s.high := by linarith
    exact_mod_cast this
  refine ⟨Ev,?_⟩
  constructor
  · exact_mod_cast pos
  · intro m z z' lm mr gz zz zT link cut
    obtain ⟨z,rfl⟩ := real_date gz
    obtain ⟨z',rfl⟩ := real_date (gz.trans zz)
    obtain ⟨n,rfl⟩ : ∃ n : ℕ, m = n+1 := ⟨(m-1).toNat,by omega⟩
    obtain ⟨k,t,w,hk,h,zw,wz⟩ := q.tie_cut55 f init big lane seen Td gd old (by omega) (by omega)
      (by exact_mod_cast gz) (by exact_mod_cast zz) (by exact_mod_cast zT) (tie_iff.mp link)
      (fun h => cut (tie_iff.mpr h))
    have := h.lo
    have := h.hi
    refine ⟨k,t,w,by omega,by omega,by omega,⟨k,t,w,rfl,rfl,rfl,h,?_⟩,by exact_mod_cast zw,by exact_mod_cast wz⟩
    exact lt_of_le_of_lt (by exact_mod_cast gz) zw
  · rintro y t w ⟨k,t,w,rfl,rfl,rfl,h,gw⟩
    refine ⟨by exact_mod_cast h.act.before,by exact_mod_cast h.act.short,inEv h.lo h.hi h.stop ?_,
      fun m => h.gone (mem_iff.mp m)⟩
    have live := h.live
    obtain ⟨o,ot,ow,sw,dead,-⟩ := firstExit (x:=Seventeen.baseAt j.A e.y k)
      (P:=fun z => (j.A.F z).kind = .member) j.ground.regular.right j.ground.regular.finite
      h.act.before.le live h.gone
    rcases ow.eq_or_lt with rfl|early
    · exact sw
    rw [h.act.held o ot.le early] at dead
    exact (dead live).elim
  · rintro y t w ⟨k,t,w,rfl,rfl,rfl,h,gw⟩ z lo hi
    obtain ⟨z,rfl,near₀⟩ := back h lo
    exact mem_iff.mpr (q.loss_held55 f init big lane Td h near₀ (by exact_mod_cast hi))
  · rintro y t w ⟨k,t,w,rfl,rfl,rfl,h,gw⟩ z lo hi
    obtain ⟨z,rfl,near₀⟩ := back h lo
    have kl := h.lo
    obtain ⟨o,ho,no⟩ := q.loss_wide55 f init big lane Td h near₀ (by exact_mod_cast hi)
    refine ⟨o,by exact_mod_cast ho.1,by exact_mod_cast ho.2,fun both => no ⟨?_,tie_iff.mp both.2⟩⟩
    refine tie_iff.mp ?_
    rw [show ((k-1:ℕ):ℤ)+1 = k by omega]
    exact both.1
  · rintro y t w ⟨k,t,w,rfl,rfl,rfl,h,gw⟩ both
    have kl := h.lo
    refine (q.loss_ready55 lane Td h).2 ⟨?_,tie_iff.mp both.2⟩
    refine tie_iff.mp ?_
    rw [show ((k-1:ℕ):ℤ)+1 = k by omega]
    exact both.1
  · intro x E lx xr lo hi live young
    obtain ⟨k,rfl⟩ : ∃ k : ℕ, x = k := ⟨x.toNat,by omega⟩
    have hp : (0:ℝ) < j.s.high := by exact_mod_cast pos
    obtain ⟨E,rfl⟩ := real_date (g:=g) (z:=E) (by linarith)
    push Not at young
    obtain ⟨o,Eo,oE,gone⟩ := young
    obtain ⟨o,rfl⟩ := real_date (g:=g) (z:=o) (by linarith)
    have near₀ : (E:ℝ) ≤ o+6*j.s.high := by linarith
    obtain ⟨a,aE,held,⟨u,ua,away⟩,why⟩ := q.birth55 f init big lane seen Td gd old (by omega) (by omega)
      (by exact_mod_cast lo) (by exact_mod_cast hi) (mem_iff.mp live) (by exact_mod_cast oE)
      (by exact_mod_cast near₀) (fun m => gone (mem_iff.mpr m))
    have run {n : ℕ} {u : Time} (h : ∀ z ∈ Set.Icc u E, member j.A (Seventeen.baseAt j.A e.y n) z) :
        ∀ z : ℝ, (u:ℝ) ≤ z → z ≤ E → e.Mem n z := by
      intro z uz zE
      obtain ⟨z,rfl⟩ := real_date uz
      exact mem_iff.mpr (h z ⟨by exact_mod_cast uz,by exact_mod_cast zE⟩)
    refine ⟨a,by exact_mod_cast aE,run held,fun s sa => ?_,?_⟩
    · have ua' : (u:ℝ) < a := by exact_mod_cast ua
      obtain ⟨z,eq⟩ := real_date (g:=u) (z:=max s u) (le_max_right _ _)
      refine ⟨z,eq ▸ le_max_left _ _,eq ▸ max_lt sa ua',fun m => away z ⟨?_,?_⟩ (mem_iff.mp m)⟩
      · have : (u:ℝ) ≤ z := eq ▸ le_max_right _ _
        exact_mod_cast this
      have : (z:ℝ) < a := eq ▸ max_lt sa ua'
      exact_mod_cast this
    have pre : ((k-1:ℕ):ℤ) = k-1 := by omega
    rcases why with ⟨link,u,ua,h⟩|⟨link,u,ua,h⟩
    · refine .inl ⟨?_,fun _ => ⟨u,by exact_mod_cast ua,?_⟩⟩
      · have := tie_iff.mpr link
        rwa [pre,sub_add_cancel] at this
      rw [←pre]
      exact run h
    refine .inr ⟨tie_iff.mpr link,fun _ => ⟨u,by exact_mod_cast ua,?_⟩⟩
    exact_mod_cast run h
  · rintro y t w ⟨k,t,w,rfl,rfl,rfl,h,gw⟩
    exact_mod_cast h.stop
  · rintro m z ⟨k,rfl,h⟩
    exact ⟨⟨k,by ring,h.1⟩,⟨k+1,by push_cast; ring,h.2.1⟩⟩
  · intro y s w z ly yr gs sw wz zT m₁ m₂ m₃
    obtain ⟨k,rfl⟩ : ∃ k : ℕ, y = k := ⟨y.toNat,by omega⟩
    obtain ⟨s,rfl⟩ := real_date gs
    obtain ⟨w,rfl⟩ := real_date (gs.trans sw)
    obtain ⟨z,rfl⟩ := real_date ((gs.trans sw).trans wz)
    have zT' : z ≤ T := by exact_mod_cast zT
    have := q.return_wait (k:=k) (by have := r.inside; omega)
      (le_self_add.trans (gd.trans (by exact_mod_cast gs))) ((zT'.trans Td).trans (dusk_room55 j v))
      (mem_iff.mp m₁) (by exact_mod_cast sw) (by exact_mod_cast wz) (fun h => m₂ (mem_iff.mpr h)) (mem_iff.mp m₃)
    exact_mod_cast this
  intro x s E lx xr gs sE ET now no
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, x = k := ⟨x.toNat,by omega⟩
  obtain ⟨s,rfl⟩ := real_date gs
  obtain ⟨E,rfl⟩ := real_date (gs.trans sE)
  obtain ⟨b,sb,bE,sw,-⟩ := firstExit (x:=Seventeen.baseAt j.A e.y k)
    (P:=fun z => ¬(j.A.F z).kind = .member) j.ground.regular.right j.ground.regular.finite
    (show s ≤ E by exact_mod_cast sE) (fun m => no (mem_iff.mpr m)) (not_not.mpr (mem_iff.mp now))
  exact ⟨b,inEv (by omega) (by omega) (bE.trans (by exact_mod_cast ET)) sw,by exact_mod_cast sb,by exact_mod_cast bE⟩

omit init big old in
/-- A member tied through to one end for its last 44 dwells is not lost with 21 pitches or fewer behind its
open side. -/
theorem Urgent.end_deep55 (h : e.CentreLoss r v T k t w)
    (G₀ : (∀ z, t ≤ z+44*j.s.high → z ≤ t → e.toRight r k z) ∨ ∀ z, t ≤ z+44*j.s.high → z ≤ t → e.toLeft r k z)
    (late : g+61*j.s.high ≤ t) (side : Bool)
    (bare : ¬supportsAt (Control.cells (j.readControl (Seventeen.baseAt j.A e.y k) t)) side) :
    delta < ((j.readControl (Seventeen.baseAt j.A e.y k) t).center.2.depth (!side)).val := by
  have ll := lane.l
  have hh := lane.h
  have rl := r.le
  have kl := h.lo
  have kr := h.hi
  have here := q.loss_test55 Td h ((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) v).trans
    h.start) le_rfl
  have tT := h.act.before.le.trans h.stop
  obtain ⟨s,hs⟩ : ∃ s : Time, s+44*j.s.high = t := by
    obtain ⟨D,hD⟩ := exists_add_of_le late
    exact ⟨g+17*j.s.high+D,by rw [hD]; ring⟩
  have gs : g ≤ s := by
    refine le_of_add_le_add_right (a:=44*j.s.high) ?_
    rw [hs]
    exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans late
  have ds : dawn j v ≤ s := le_self_add.trans (gd.trans gs)
  have near₀ {z : Time} (sz : s ≤ z) : t ≤ z+44*j.s.high := by
    rw [←hs]
    exact add_le_add sz (mul_le_mul_of_nonneg_right (by norm_num) zero_le)
  have ab : c ≤ dawn j v := le_self_add.trans (q.land.near.le.trans (q.land.drySide.le.trans
    (le_self_add.trans (dawn_late j v))))
  have out {m : ℕ} (on : m < j.s.Q) (off : m < r.L ∨ r.R ≤ m) {z : Time} (hz : z ∈ Set.Icc s t) :
      member j.A (Seventeen.baseAt j.A e.y m) z :=
    q.outer55 seen on off (ds.trans hz.1) ((hz.2.trans tT).trans Td)
  have fence {m : ℕ} (on : m+1 < j.s.Q) (off : m+1 < r.L ∨ r.R ≤ m) {z : Time} (hz : z ∈ Set.Icc s t) :
      e.tied m z := by
    have zd := (hz.2.trans tT).trans Td
    exact ⟨out (by omega) (by omega) hz,out on (by omega) hz,q.ridge_joint f lane.cover on off
      ⟨ab.trans (ds.trans hz.1),(zd.trans (dusk_room55 j v)).trans q.room.le⟩
      (fun n o u y => seen n o u ⟨y.1,y.2.trans zd⟩)⟩
  have inner {m : ℕ} (dir : Bool) (m₀ : 0 < m) (on : m+1 < j.s.Q) {z : Time} (hz : z ∈ Set.Icc s t)
      (live : member j.A (Seventeen.baseAt j.A e.y m) z) :
      ¬endCell dir (j.A.F (j.A.h (Seventeen.baseAt j.A e.y m) z)).toHead := by
    have zd := (hz.2.trans tT).trans Td
    have plant : e.planted r c z := fun n o u y => seen n o u ⟨y.1,y.2.trans zd⟩
    by_cases band : r.L ≤ m ∧ m < r.R
    · exact q.bay_placed_inner f lane band.1 band.2 ((add_le_add_right (mul_le_mul_of_nonneg_right
        (by norm_num) zero_le) v).trans (ds.trans hz.1)) (zd.trans (dusk_room55 j v)) plant live dir
    have main := q.standing lane.cover (k:=m) ⟨by omega,by omega⟩
      ⟨ab.trans (ds.trans hz.1),(zd.trans (dusk_room55 j v)).trans q.room.le⟩ plant
    change ¬index (j.markAt (Nineteen.place j.s e.y m) z).toHead = _
    rw [index,q.still_at f (by omega) main,Int.emod_eq_of_lt (by omega) (by change (m:ℤ) < j.s.Q; omega)]
    cases dir
    · change ¬(m:ℤ) = 0
      omega
    change ¬(m:ℤ) = (j.s.Q:ℤ)-1
    omega
  have guard' {m : ℕ} (on : m < j.s.Q) {z : Time} (hz : z ∈ Set.Icc s t) :
      guard j.M j.h (Seventeen.baseAt j.A e.y m) z true :=
    (q.early_tests on (((hz.2.trans tT).trans Td).trans (dusk_room55 j v))).check (.inl rfl)
      ((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) v).trans (ds.trans hz.1)) le_rfl
  have st : s ≤ t := hs ▸ le_self_add
  have at₀ : t ∈ Set.Icc s t := ⟨st,le_rfl⟩
  rcases G₀ with G|G
  · have ties {m : ℕ} (km : k ≤ m) (mk : m ≤ k+21) {z : Time} (hz : z ∈ Set.Icc s t) : e.tied m z := by
      by_cases band : m < r.R
      · exact G z (near₀ hz.1) hz.2 m km band
      exact fence (by omega) (by omega) hz
    cases side
    · refine deep_row (dir:=true) (s:=s) (by omega) hs.le (fun n hn => ?_) (fun n hn z hz => ?_)
        (fun n hn z hz => ?_)
      · simp only [Support.walk,ite_true]
        refine ⟨j.ground,st,fun z hz => ?_,fun z hz => guard' (by omega) hz⟩
        rcases Nat.lt_or_ge n 22 with lt|ge
        · exact (ties (by omega) (by omega) hz).1
        have g := (ties (m:=k+21) (by omega) (by omega) hz).2.1
        rw [show n = 22 by omega]
        exact g
      · simp only [Support.walk,ite_true]
        exact joint_contact.mp (ties (m:=k+n) (by omega) (by omega) hz).2.2
      simp only [Support.walk,ite_true]
      exact inner true (by omega) (by omega) hz (ties (m:=k+n) (by omega) (by omega) hz).1
    have g := ties le_rfl (by omega) at₀
    exact (bare (backed_side here (joint_contact.mp g.2.2) (by rw [forward_site]; exact g.2.1))).elim
  have ties {m : ℕ} (km : m < k) (mk : k ≤ m+22) {z : Time} (hz : z ∈ Set.Icc s t) : e.tied m z := by
    by_cases band : r.L ≤ m+1
    · exact G z (near₀ hz.1) hz.2 m band km
    exact fence (by omega) (by omega) hz
  cases side
  · obtain ⟨n,rfl⟩ : ∃ n, k = n+1 := ⟨k-1,by omega⟩
    have g := ties (m:=n) (by omega) (by omega) at₀
    exact (bare (backed_side here (joint_back.mp g.2.2) (by rw [prior_site]; exact g.1))).elim
  refine deep_row (dir:=false) (s:=s) (by omega) hs.le (fun n hn => ?_) (fun n hn z hz => ?_)
    (fun n hn z hz => ?_)
  · simp only [Support.walk,Bool.false_eq_true,ite_false]
    refine ⟨j.ground,st,fun z hz => ?_,fun z hz => guard' (by omega) hz⟩
    rcases Nat.eq_zero_or_pos n with rfl|pos
    · have g := (ties (m:=k-1) (by omega) (by omega) hz).2.1
      rwa [Nat.sub_add_cancel (by omega)] at g
    exact (ties (by omega) (by omega) hz).1
  · simp only [Support.walk,Bool.false_eq_true,ite_false]
    obtain ⟨m,hm⟩ : ∃ m, k-n = m+1 := ⟨k-n-1,by omega⟩
    have g := ties (m:=m) (by omega) (by omega) hz
    rw [hm]
    exact joint_back.mp g.2.2
  simp only [Support.walk,Bool.false_eq_true,ite_false]
  obtain ⟨m,hm⟩ : ∃ m, k-n = m+1 := ⟨k-n-1,by omega⟩
  have g := ties (m:=m) (by omega) (by omega) hz
  rw [hm]
  exact inner false (by omega) (by omega) hz g.2.1
end

def centreUnretired (e : j.RecoveryWindow) (r : Rims j.s) (v g w : Time) : Prop :=
  ∀ k t w', r.L ≤ k → k < r.R → g < w' → w' ≤ w → e.original v k w' →
    PhysicalRead j.A (Seventeen.baseAt j.A e.y k) t w' → ¬e.centreOrder k t
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
