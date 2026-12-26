module

public import Bind22.WallBase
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

/-! The band of an opening that may reach an end of the row is a `Front.World`, and its refills are lost slowly. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen Support
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k m n : ℕ} {a b c g o s t u v w z E T : Time}
  {e : j.RecoveryWindow} {r : Rims j.s} {dir side : Bool}

theorem wtie_left_w (on : k < j.s.Q) : e.WTie_w (k:ℤ) (z:ℝ) ↔
    member j.A (Seventeen.baseAt j.A e.y k) z ∧ e.bound_w k false z := by
  have := wtie_of_w (e:=e) (side:=false) (z:=z) on
  simpa only [tieOf,Bool.false_eq_true,ite_false] using this

theorem wtie_right_w (on : k < j.s.Q) : e.WTie_w ((k:ℤ)+1) (z:ℝ) ↔
    member j.A (Seventeen.baseAt j.A e.y k) z ∧ e.bound_w k true z := by
  have := wtie_of_w (e:=e) (side:=true) (z:=z) on
  simpa only [tieOf,ite_true] using this

/-- A member open on a side where the row goes on is not tied on both sides. -/
theorem not_both_w (on : k < j.s.Q) (off : onward j.s k side) (no : ¬e.bound_w k side z) :
    ¬(e.WTie_w (k:ℤ) (z:ℝ) ∧ e.WTie_w ((k:ℤ)+1) (z:ℝ)) := by
  rintro ⟨l,h⟩
  cases side
  · exact no ((wtie_left_w on).mp l).2
  exact no ((wtie_right_w on).mp h).2

theorem row_pos_w (j : Stage p d) : 0 < j.s.Q := by have := (stages j.s).1; omega

section
variable (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
  (clear : e.nearClear r) (seen : e.heldFlanks r c (dusk55 j v)) (Td : T ≤ dusk55 j v)
  (clean : j.Swept e.y r (eve_w j v) T)
  (calm : ∀ {k a t w}, r.L ≤ k → k < r.R → w ≤ T → ∀ h : e.Refill v k a t w, h.unforged)
  (gd : dawn j v+j.s.high ≤ g)
  (old : ∀ k t w, r.L ≤ k → k < r.R → g < w → w ≤ T → e.original v k w →
    PhysicalRead j.A (Seventeen.baseAt j.A e.y k) t w → ¬e.centreOrder k t)
include q f init big clear seen Td clean calm gd old

/-- The band is a `Front.World` from g to T, also when it reaches an end of the row. -/
theorem Urgent.wall_world_w : ∃ Ev : Finset ℝ,
    Front.World (r.L:ℤ) (r.R:ℤ) (j.s.high:ℝ) (g:ℝ) (T:ℝ) e.WMem_w e.WTie_w (e.CentreLost r v T g) Ev := by
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have hp : (0:ℝ) < j.s.high := by exact_mod_cast pos
  have Qp := row_pos_w j
  have ins := r.inside
  have fin (k : ℕ) := j.ground.regular.finite (Seventeen.baseAt j.A e.y k) T
  let Ev : Finset ℝ := (Finset.Ico r.L r.R).biUnion fun k => (fin k).toFinset.image (fun w : Time => (w:ℝ))
  have inEv {k : ℕ} {w : Time} (kl : r.L ≤ k) (kr : k < r.R) (hw : w ≤ T)
      (sw : switch j.A.h (Seventeen.baseAt j.A e.y k) w) : (w:ℝ) ∈ Ev := by
    refine Finset.mem_biUnion.mpr ⟨k,Finset.mem_Ico.mpr ⟨kl,kr⟩,Finset.mem_image.mpr ⟨w,?_,rfl⟩⟩
    exact (fin k).mem_toFinset.mpr ⟨hw,sw⟩
  have back {t : Time} {z : ℝ} {k w} (h : e.CentreLoss r v T k t w) (near₀ : (t:ℝ)-46*j.s.high ≤ z) :
      ∃ z' : Time, z = z' ∧ t ≤ z'+46*j.s.high := by
    have start : (v:ℝ)+51200*j.s.high ≤ t := by exact_mod_cast h.start
    obtain ⟨z',rfl⟩ := real_date (g:=v) (z:=z) (by linarith)
    refine ⟨z',rfl,?_⟩
    have : (t:ℝ) ≤ z'+46*j.s.high := by linarith
    exact_mod_cast this
  have out {n : ℕ} (on : n < j.s.Q) (off : n < r.L ∨ r.R ≤ n) {z : Time} (gz : g ≤ z) (zT : z ≤ T) :
      member j.A (Seventeen.baseAt j.A e.y n) z :=
    q.held_outer seen on off (le_self_add.trans (gd.trans gz)) (zT.trans Td)
  refine ⟨Ev,?_⟩
  constructor
  · exact hp
  · intro m z z' lm mr gz zz zT link cut
    obtain ⟨z,rfl⟩ := real_date gz
    obtain ⟨z',rfl⟩ := real_date (gz.trans zz)
    have gz' : g ≤ z := by exact_mod_cast gz
    have zz' : z ≤ z' := by exact_mod_cast zz
    have zT' : z' ≤ T := by exact_mod_cast zT
    obtain ⟨n,rfl⟩ : ∃ n : ℕ, m = n := ⟨m.toNat,by omega⟩
    have some : ∃ (k : ℕ) (t w : Time), (k = n ∨ k+1 = n) ∧ e.CentreLoss r v T k t w ∧ z < w ∧ w ≤ z' := by
      rcases Nat.eq_zero_or_pos n with rfl|n₀
      · rw [Nat.cast_zero,wtie_zero_w] at link cut
        by_cases band : 0 < r.R
        · obtain ⟨t,w,h,zw,wz,-⟩ := q.wall_loss_between_w f init big Td calm gd old (k:=0) (by omega) band gz' zz' zT'
            link cut
          exact ⟨0,t,w,.inl rfl,h,zw,wz⟩
        exact (cut (out Qp (.inr (by omega)) (gz'.trans zz') zT')).elim
      rcases eq_or_lt_of_le (show n ≤ j.s.Q by omega) with rfl|lt
      · rw [wtie_top_w Qp] at link cut
        by_cases band : r.L < j.s.Q
        · obtain ⟨t,w,h,zw,wz,-⟩ := q.wall_loss_between_w f init big Td calm gd old (k:=j.s.Q-1) (by omega) (by omega)
            gz' zz' zT' link cut
          exact ⟨j.s.Q-1,t,w,.inr (by omega),h,zw,wz⟩
        exact (cut (out (n:=j.s.Q-1) (by omega) (.inl (by omega)) (gz'.trans zz') zT')).elim
      obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := ⟨n-1,by omega⟩
      rw [Nat.cast_succ,wtie_iff_w lt] at link cut
      obtain ⟨n',t,w,hn,h,zw,wz⟩ := q.wall_tie_cut_w f init big seen Td calm gd old lt gz' zz' zT' link cut
      exact ⟨n',t,w,by omega,h,zw,wz⟩
    obtain ⟨k,t,w,hk,h,zw,wz⟩ := some
    have := h.lo
    have := h.hi
    refine ⟨k,t,w,by omega,by omega,by omega,⟨k,t,w,rfl,rfl,rfl,h,?_⟩,by exact_mod_cast zw,by exact_mod_cast wz⟩
    exact lt_of_le_of_lt gz' zw
  · rintro y t w ⟨k,t,w,rfl,rfl,rfl,h,gw⟩
    have on : k < j.s.Q := h.hi.trans_le ins
    refine ⟨by exact_mod_cast h.act.before,by exact_mod_cast h.act.short,inEv h.lo h.hi h.stop ?_,
      fun m => h.gone ((wmem_iff_w on).mp m)⟩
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
    exact .inl (mem_iff.mpr (q.wall_loss_held_w f init big clear seen Td clean h near₀ (by exact_mod_cast hi)))
  · rintro y t w ⟨k,t,w,rfl,rfl,rfl,h,gw⟩ z lo hi
    obtain ⟨z,rfl,near₀⟩ := back h lo
    obtain ⟨o,ho,side,off,no⟩ := q.wall_loss_wide_w f init big clear seen Td clean h near₀ (by exact_mod_cast hi)
    exact ⟨o,by exact_mod_cast ho.1,by exact_mod_cast ho.2,not_both_w (h.hi.trans_le ins) off no⟩
  · rintro y t w ⟨k,t,w,rfl,rfl,rfl,h,gw⟩
    obtain ⟨side,off,no⟩ := (q.wall_loss_ready_w f clear seen Td clean h).2
    exact not_both_w (h.hi.trans_le ins) off no
  · intro x E lx xr lo hi live young
    obtain ⟨k,rfl⟩ : ∃ k : ℕ, x = k := ⟨x.toNat,by omega⟩
    have on : k < j.s.Q := by omega
    obtain ⟨E,rfl⟩ := real_date (g:=g) (z:=E) (by linarith)
    push Not at young
    obtain ⟨o,Eo,oE,gone⟩ := young
    obtain ⟨o,rfl⟩ := real_date (g:=g) (z:=o) (by linarith)
    have near₀ : (E:ℝ) ≤ o+6*j.s.high := by linarith
    have live' := (wmem_iff_w on).mp live
    obtain ⟨a,aE,held,⟨u,ua,away⟩,side,off,meet,u',u'a,keep⟩ := q.wall_birth_w f init big clear seen Td clean
      calm gd old (k:=k) (by omega) (by exact_mod_cast lo) (by exact_mod_cast hi) live' (by exact_mod_cast oE)
      (by exact_mod_cast near₀) (fun m => gone ((wmem_iff_w on).mpr m))
    have run {n : ℕ} {u : Time} (h : ∀ z ∈ Set.Icc u E, member j.A (Seventeen.baseAt j.A e.y n) z) :
        ∀ z : ℝ, (u:ℝ) ≤ z → z ≤ E → e.WMem_w n z := by
      intro z uz zE
      obtain ⟨z,rfl⟩ := real_date uz
      exact .inl (mem_iff.mpr (h z ⟨by exact_mod_cast uz,by exact_mod_cast zE⟩))
    refine ⟨a,by exact_mod_cast aE,run held,fun s sa => ?_,?_⟩
    · have ua' : (u:ℝ) < a := by exact_mod_cast ua
      obtain ⟨z,eq⟩ := real_date (g:=u) (z:=max s u) (le_max_right _ _)
      refine ⟨z,eq ▸ le_max_left _ _,eq ▸ max_lt sa ua',fun m => away z ⟨?_,?_⟩ ((wmem_iff_w on).mp m)⟩
      · have : (u:ℝ) ≤ z := eq ▸ le_max_right _ _
        exact_mod_cast this
      have : (z:ℝ) < a := eq ▸ max_lt sa ua'
      exact_mod_cast this
    have peer := keep E ⟨u'a.le.trans aE,le_rfl⟩
    cases side
    · simp only [onward,Bool.false_eq_true,ite_false] at off
      simp only [Support.walk,Bool.false_eq_true,ite_false] at keep peer
      refine .inl ⟨(wtie_left_w on).mpr ⟨live',fun _ => ⟨peer,meet⟩⟩,fun _ => ⟨u',by exact_mod_cast u'a,?_⟩⟩
      rw [show (k:ℤ)-1 = ((k-1:ℕ):ℤ) by omega]
      exact run keep
    simp only [Support.walk,ite_true] at keep peer
    refine .inr ⟨(wtie_right_w on).mpr ⟨live',fun _ => ⟨peer,meet⟩⟩,fun _ => ⟨u',by exact_mod_cast u'a,?_⟩⟩
    exact_mod_cast run keep
  · rintro y t w ⟨k,t,w,rfl,rfl,rfl,h,gw⟩
    exact_mod_cast h.stop
  · intro m z link
    unfold WTie_w at link
    split_ifs at link with h₀ hQ
    · subst h₀
      exact ⟨.inr (.inl (by norm_num)),.inl link⟩
    · exact ⟨.inl (hQ ▸ link),.inr (.inr hQ)⟩
    obtain ⟨k,rfl,h⟩ := link
    exact ⟨.inl ⟨k,by ring,h.1⟩,.inl ⟨k+1,by push_cast; ring,h.2.1⟩⟩
  · intro y s w z ly yr gs sw wz zT m₁ m₂ m₃
    obtain ⟨k,rfl⟩ : ∃ k : ℕ, y = k := ⟨y.toNat,by omega⟩
    have on : k < j.s.Q := by omega
    obtain ⟨s,rfl⟩ := real_date gs
    obtain ⟨w,rfl⟩ := real_date (gs.trans sw)
    obtain ⟨z,rfl⟩ := real_date ((gs.trans sw).trans wz)
    have zT' : z ≤ T := by exact_mod_cast zT
    have := q.return_wait (k:=k) on
      (le_self_add.trans (gd.trans (by exact_mod_cast gs))) ((zT'.trans Td).trans (dusk_room55 j v))
      ((wmem_iff_w on).mp m₁) (by exact_mod_cast sw) (by exact_mod_cast wz) (fun h => m₂ ((wmem_iff_w on).mpr h))
      ((wmem_iff_w on).mp m₃)
    exact_mod_cast this
  intro x s E lx xr gs sE ET now no
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, x = k := ⟨x.toNat,by omega⟩
  have on : k < j.s.Q := by omega
  obtain ⟨s,rfl⟩ := real_date gs
  obtain ⟨E,rfl⟩ := real_date (gs.trans sE)
  obtain ⟨b,sb,bE,sw,-⟩ := firstExit (x:=Seventeen.baseAt j.A e.y k)
    (P:=fun z => ¬(j.A.F z).kind = .member) j.ground.regular.right j.ground.regular.finite
    (show s ≤ E by exact_mod_cast sE) (fun m => no ((wmem_iff_w on).mpr m)) (not_not.mpr ((wmem_iff_w on).mp now))
  exact ⟨b,inEv (by omega) (by omega) (bE.trans (by exact_mod_cast ET)) sw,by exact_mod_cast sb,by exact_mod_cast bE⟩

omit calm old in
/-- A band member away at o is not lost before 255 dwells. -/
theorem Urgent.wall_slow_w (gs : g ≤ s) : Front.Slow (j.s.high:ℝ) (s:ℝ) e.WMem_w (e.CentreLost r v T g) := by
  constructor
  rintro n o t w so ow ⟨k,t,w,rfl,rfl,rfl,loss,gw⟩ gone
  have on : k < j.s.Q := loss.hi.trans_le r.inside
  obtain ⟨o,rfl⟩ := real_date so
  have so' : s ≤ o := by exact_mod_cast so
  have ow' : o < w := by exact_mod_cast ow
  have gone' : ¬member j.A (Seventeen.baseAt j.A e.y k) o := fun x => gone ((wmem_iff_w on).mpr x)
  have dO : dawn j v ≤ o := le_self_add.trans (gd.trans (gs.trans so'))
  have ot : o < t := by
    by_contra! late
    refine gone' ?_
    unfold member
    rw [loss.act.held o late ow']
    exact loss.live
  have td := (loss.act.before.le.trans loss.stop).trans Td
  obtain ⟨-,-,a,oa,at₀,-,run,-,full⟩ := reborn f (q.early_tests on (td.trans (dusk_room55 j v)))
    (q.old_young55 f init big on td) loss.live ((stride (by norm_num) v).trans dO) ot.le gone'
  have long := last_margin run full.ge (q.wall_loss_ready_w f clear seen Td clean loss).1
  have h₁ : (a:ℝ)+260*j.s.high < t := by exact_mod_cast long
  have h₂ : (o:ℝ) < a := by exact_mod_cast oa
  have h₃ : (t:ℝ) < w := by exact_mod_cast loss.act.before
  have hp : (0:ℝ) < j.s.high := by exact_mod_cast j.M.P.pos.trans_le j.M.P.ordered
  linarith
end
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
