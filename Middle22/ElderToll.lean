module

public import Middle22.ElderBand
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

/-! Every late loss of the physical band is paid for by an old member. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k m n : ℕ} {a b c g o s t u v w x z E T : Time}
  {e : j.RecoveryWindow} {r : Rims j.s} {dir : Bool}

section
variable (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
  (lane : e.Bay r) (seen : e.planted r c (dusk55 j v)) (lends : j.Lends) (Td : T ≤ dusk55 j v)
  (gd : dawn j v+j.s.high ≤ g) (loyal : e.centreUnretired r v g T) (gs : g+133*j.s.high ≤ s) (ET : E+40*j.s.high ≤ T)
include q f init big lane seen Td gd loyal gs ET

omit seen loyal in
/-- A band member that was away since s was born since. -/
theorem Urgent.born_at {y : ℤ} {o z : ℝ} (Ly : (r.L:ℤ) ≤ y) (yR : y < r.R) (so : (s:ℝ) ≤ o) (oz : o ≤ z) (zE : z ≤ E)
    (gone : ¬e.Mem y o) (live : e.Mem y z) : ∃ x, o < x ∧ x ≤ z ∧ (∀ u, x ≤ u → u ≤ z → e.Mem y u) ∧
      (∀ u < x, ∃ y', u ≤ y' ∧ y' < x ∧ ¬e.Mem y y') ∧ (e.Born false y x ∨ e.Born true y x) := by
  have hh := lane.h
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
    (q.old_young55 f init big on zd) (mem_iff.mp live) ((stride (by norm_num) v).trans dO) oz'
    (fun m => gone (mem_iff.mpr m))
  have latent := (h.born.issued (h.held x ⟨le_rfl,h.ordered⟩) (j.protocol f).heal).1
  refine ⟨x,by exact_mod_cast ox,by exact_mod_cast xz,fun y xy yz => ?_,fun y yx => ?_,?_⟩
  · obtain ⟨y,rfl⟩ := real_date xy
    exact mem_iff.mpr (run.live y ⟨by exact_mod_cast xy,by exact_mod_cast yz⟩)
  · have ux : (u:ℝ) < x := by exact_mod_cast h.before
    obtain ⟨z',eq⟩ := real_date (g:=u) (z:=max y u) (le_max_right _ _)
    refine ⟨z',eq ▸ le_max_left _ _,eq ▸ max_lt yx ux,fun m => ?_⟩
    have m := mem_iff.mp m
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

include lends in
theorem Urgent.core_band : Front.Core (r.L:ℤ) (r.R:ℤ) (j.s.high:ℝ) (s:ℝ) (E:ℝ) e.Mem e.Tie (e.CentreLost r v T g) e.Heft
    (e.Born false) (e.Born true) := by
  have ll := lane.l
  have hh := lane.h
  have hp : (0:ℝ) < j.s.high := by exact_mod_cast j.M.P.pos.trans_le j.M.P.ordered
  have ET' : E ≤ T := le_self_add.trans ET
  have gs' : g ≤ s := le_self_add.trans gs
  have loyal' : ∀ k t w, r.L ≤ k → k < r.R → g < w → w ≤ T → e.original v k w →
    PhysicalRead j.A (Seventeen.baseAt j.A e.y k) t w → ¬e.centreOrder k t := fun k t w a b c d => loyal k t w a b c d
  constructor
  · rintro y t w ⟨k,t,w,rfl,rfl,rfl,h,gw⟩
    exact ⟨by exact_mod_cast h.lo,by exact_mod_cast h.hi⟩
  · rintro y t w ⟨k,t,w,rfl,rfl,rfl,h,gw⟩ u tu uw
    obtain ⟨u,rfl⟩ := real_date tu
    refine mem_iff.mpr ?_
    unfold member
    rw [h.act.held u (by exact_mod_cast tu) (by exact_mod_cast uw)]
    exact h.live
  · intro n y z Ln nR sy yz zE live gone
    obtain ⟨k,rfl⟩ : ∃ k : ℕ, n = k := ⟨n.toNat,by omega⟩
    obtain ⟨y,rfl⟩ := real_date sy
    obtain ⟨z,rfl⟩ := real_date yz
    have gy : g ≤ y := gs'.trans (by exact_mod_cast sy)
    obtain ⟨t,w,h,yw,wz,all⟩ := q.loss_between55 f init big lane seen Td gd loyal' (k:=k) (by omega) (by omega) gy
      (by exact_mod_cast yz) (le_trans (by exact_mod_cast zE) ET') (mem_iff.mp live) (fun m => gone (mem_iff.mpr m))
    refine ⟨t,w,⟨k,t,w,rfl,rfl,rfl,h,gy.trans_lt yw⟩,by exact_mod_cast yw,by exact_mod_cast wz,fun u yu uw => ?_⟩
    obtain ⟨u,rfl⟩ := real_date yu
    exact mem_iff.mpr (all u ⟨by exact_mod_cast yu,by exact_mod_cast uw⟩)
  · exact fun a b c d e' f' g' => q.born_at f init big lane Td gd gs ET a b c d e' f' g'
  · exact fun n z => heft_cap
  · intro n o y z Ln nR so oy yz zE gone stay
    obtain ⟨x,ox,xy,run,-,h⟩ := q.born_at f init big lane Td gd gs ET Ln nR so oy.le (yz.trans zE) gone
      (stay y le_rfl yz)
    have all (u) (xu : x ≤ u) (uz : u ≤ z) : e.Mem n u := by
      rcases le_total u y with l|l
      · exact run u xu l
      exact stay u l uz
    rcases h with h|h
    · exact (q.rise_at f init big lane seen Td gd loyal gs ET Ln nR (so.trans_lt ox) xy (yz.trans zE) h run).trans
        (q.rise_at f init big lane seen Td gd loyal gs ET Ln nR (so.trans_lt ox) (xy.trans yz) zE h all).symm
    exact (q.rise_at f init big lane seen Td gd loyal gs ET Ln nR (so.trans_lt ox) xy (yz.trans zE) h run).trans
        (q.rise_at f init big lane seen Td gd loyal gs ET Ln nR (so.trans_lt ox) (xy.trans yz) zE h all).symm
  rintro n o t w ⟨k,t,w,rfl,rfl,rfl,h,gw⟩ so ow wE gone
  have kl := h.lo
  have kr := h.hi
  obtain ⟨o,rfl⟩ := real_date so
  have so' : s ≤ o := by exact_mod_cast so
  have wE' : w ≤ E := by exact_mod_cast wE
  rw [heft_eq]
  refine (q.saw f init big lane seen lends Td gd loyal h (gs.trans so') (by exact_mod_cast ow)
    ((add_le_add_left wE' _).trans ET) (fun m => gone (mem_iff.mpr m))).imp_right ?_
  rintro ⟨x,ox,xt,near₀,all,meet,side,more⟩
  have xd := ((xt.trans h.act.before.le).trans h.stop).trans Td
  have dx : dawn j v ≤ x := (le_self_add.trans gd).trans ((gs'.trans so').trans ox.le)
  have tie (dir : Bool) : e.Tie (tieOf dir (k:ℤ)) (x:ℝ) := (tie_of (by omega)).mpr ⟨all x ⟨le_rfl,xt⟩,
    q.row_peer f init big lane seen (by omega) (by omega) dx xd (all x ⟨le_rfl,xt⟩) (meet dir),meet dir⟩
  refine ⟨x,by exact_mod_cast ox,by exact_mod_cast xt,by exact_mod_cast near₀,fun u xu ut => ?_,
    by simpa [tieOf] using tie false,by simpa [tieOf] using tie true,?_⟩
  · obtain ⟨u,rfl⟩ := real_date xu
    exact mem_iff.mpr (all u ⟨by exact_mod_cast xu,by exact_mod_cast ut⟩)
  rw [←heft_eq,←heft_eq (k:=Support.walk side k 1),←kin_walk (by omega)] at more
  cases side
  · exact .inl (by simpa [kinOf,heft_eq] using more)
  exact .inr (by simpa [kinOf,heft_eq] using more)

omit f init big loyal in
theorem Urgent.beyond {y : ℤ} {z : ℝ} (off : y = r.L-1 ∨ y = r.R) (sz : (s:ℝ) ≤ z) (zE : z ≤ E) : e.Mem y z := by
  have le := r.le
  have ll := lane.l
  have hh := lane.h
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, y = k := ⟨y.toNat,by omega⟩
  obtain ⟨z,rfl⟩ := real_date sz
  have sz' : s ≤ z := by exact_mod_cast sz
  have zE' : z ≤ E := by exact_mod_cast zE
  exact mem_iff.mpr (q.outer55 seen (by omega) (by omega) ((le_self_add.trans gd).trans ((le_self_add.trans gs).trans sz'))
    ((zE'.trans (le_self_add.trans ET)).trans Td))

include lends in
theorem Urgent.half_left : Front.Half (r.L:ℤ) (r.R:ℤ) (j.s.high:ℝ) (s:ℝ) (E:ℝ) e.Mem e.Tie (e.CentreLost r v T g) e.Heft
    (e.Born false) (e.Born true) := by
  have kin (n : ℤ) : n-1 = kinOf false n := by simp only [kinOf,Bool.false_eq_true,ite_false]
  have kin' (n : ℤ) : n+1 = kinOf true n := by simp only [kinOf,ite_true]
  have tie (n : ℤ) : n = tieOf false n := by simp only [tieOf,Bool.false_eq_true,ite_false]
  have tie' (n : ℤ) : n+1 = tieOf true n := by simp only [tieOf,ite_true]
  have rear (n : ℤ) : n-1 = rearOf false n := by simp only [rearOf,Bool.false_eq_true,ite_false]
  refine ⟨q.core_band f init big lane seen lends Td gd loyal gs ET,
    fun a b => q.beyond lane seen Td gd gs ET (.inl rfl) a b,
    fun {n b z} a₁ a₂ c d e' h stay => ?_,fun {n b z} a₁ a₂ c d e' h stay => ?_,fun {n b} a₁ a₂ c d h => ?_,
    fun {n a w z} a₁ a₂ c h d e' f' mate links loads gone => ?_,
    fun {n a w b} a₁ a₂ c h d e' f' mate links loads gone => ?_⟩
  · have := q.rise_at (dir:=false) f init big lane seen Td gd loyal gs ET a₁ a₂ c d e' h stay
    rwa [←kin] at this
  · rw [kin] at stay ⊢
    exact q.hold_at (dir:=false) f init big lane seen Td gd loyal gs ET a₁ a₂ c d e' h stay
  · have := q.firm_at (dir:=true) f init big lane seen Td gd loyal gs ET a₁ a₂ c d h
    rw [←kin',←tie'] at this
    exact this.imp_right fun x _ => x
  · have lk : ∀ u, a ≤ u → u < w → (inner r false n → e.Tie (rearOf false n) u) ∧ e.Tie (tieOf false n) u := by
      intro u x y
      rw [←rear,←tie]
      exact ⟨fun h => (links u x y).1 (by simpa only [inner,Bool.false_eq_true,ite_false] using h),(links u x y).2⟩
    rw [kin] at mate
    refine (q.fate_at (dir:=false) f init big lane seen Td gd loyal gs ET a₁ a₂ c d e' f' h mate lk
      (fun u x y => ?_) (fun u x y => ?_)).2
    · rw [←kin]; exact loads u x y
    rw [←tie]; exact gone u x y
  have lk : ∀ u, a ≤ u → u < w → (inner r false n → e.Tie (rearOf false n) u) ∧ e.Tie (tieOf false n) u := by
    intro u x y
    rw [←rear,←tie]
    exact ⟨fun h => (links u x y).1 (by simpa only [inner,Bool.false_eq_true,ite_false] using h),(links u x y).2⟩
  rw [kin] at mate
  refine q.barren_at (dir:=false) f init big lane seen Td gd loyal gs ET a₁ a₂ c d e' f' h mate lk
    (fun u x y => ?_) (fun u x y => ?_)
  · rw [←kin]; exact loads u x y
  rw [←tie]; exact gone u x y

include lends in
theorem Urgent.half_right : Front.Half (1-(r.R:ℤ)) (1-(r.L:ℤ)) (j.s.high:ℝ) (s:ℝ) (E:ℝ) (fun m => e.Mem (-m))
    (fun m => e.Tie (1-m)) (fun y => e.CentreLost r v T g (-y)) (fun m => e.Heft (-m)) (fun m => e.Born true (-m))
    (fun m => e.Born false (-m)) := by
  have kin (n : ℤ) : -(n-1) = kinOf true (-n) := by simp only [kinOf,ite_true]; ring
  have kin' (n : ℤ) : -(n+1) = kinOf false (-n) := by simp only [kinOf,Bool.false_eq_true,ite_false]; ring
  have tie (n : ℤ) : 1-n = tieOf true (-n) := by simp only [tieOf,ite_true]; ring
  have tie' (n : ℤ) : 1-(n+1) = tieOf false (-n) := by simp only [tieOf,Bool.false_eq_true,ite_false]; ring
  have rear (n : ℤ) : 1-(n-1) = rearOf true (-n) := by simp only [rearOf,ite_true]; ring
  refine ⟨(q.core_band f init big lane seen lends Td gd loyal gs ET).flip,fun a b => ?_,
    fun a b c d e' h stay => ?_,fun a b c d e' h stay => ?_,fun a b c d h => ?_,
    fun {n a w z} a₁ a₂ c h d e' f' mate links loads gone => ?_,
    fun {n a w b} a₁ a₂ c h d e' f' mate links loads gone => ?_⟩
  · exact q.beyond lane seen Td gd gs ET (.inr (by ring)) a b
  · simp only [kin]
    exact q.rise_at f init big lane seen Td gd loyal gs ET (by omega) (by omega) c d e' h stay
  · simp only [kin] at stay ⊢
    exact q.hold_at f init big lane seen Td gd loyal gs ET (by omega) (by omega) c d e' h stay
  · simp only [kin',tie']
    exact (q.firm_at f init big lane seen Td gd loyal gs ET (by omega) (by omega) c d h).imp_right fun x _ => x
  · have lk : ∀ u, a ≤ u → u < w → (inner r true (-n) → e.Tie (rearOf true (-n)) u) ∧ e.Tie (tieOf true (-n)) u := by
      intro u x y
      rw [←rear,←tie]
      exact ⟨fun h => (links u x y).1 (by simp only [inner,ite_true] at h; omega),(links u x y).2⟩
    simp only [kin] at mate
    refine (q.fate_at (dir:=true) f init big lane seen Td gd loyal gs ET (by omega) (by omega) c d e' f' h mate lk
      (fun u x y => ?_) (fun u x y => ?_)).2
    · rw [←kin]; exact loads u x y
    rw [←tie]; exact gone u x y
  have lk : ∀ u, a ≤ u → u < w → (inner r true (-n) → e.Tie (rearOf true (-n)) u) ∧ e.Tie (tieOf true (-n)) u := by
    intro u x y
    rw [←rear,←tie]
    exact ⟨fun h => (links u x y).1 (by simp only [inner,ite_true] at h; omega),(links u x y).2⟩
  simp only [kin] at mate
  refine q.barren_at (dir:=true) f init big lane seen Td gd loyal gs ET (by omega) (by omega) c d e' f' h mate lk
    (fun u x y => ?_) (fun u x y => ?_)
  · rw [←kin]; exact loads u x y
  rw [←tie]; exact gone u x y
end
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.half_right
