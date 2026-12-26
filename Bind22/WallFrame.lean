module

public import Bind22.WallBand
public import Short22.WallToll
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

/-- Band pitch y was born at x, after s and by E, from its neighbour in direction dir. -/
def WBorn_w (e : j.RecoveryWindow) (r : Rims j.s) (s E : Time) (dir : Bool) (y : ℤ) (x : ℝ) : Prop :=
  (r.L:ℤ) ≤ y ∧ y < r.R ∧ (s:ℝ) < x ∧ x ≤ E ∧ e.Born dir y x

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

/-- No band pitch is born from a donor with fewer than 21 pitches of the row behind it. -/
theorem Urgent.wall_shallow_w {y : ℤ} {x : ℝ} (h : e.WBorn_w r s E dir y x) :
    if dir then y+22 < j.s.Q else 22 ≤ y := by
  obtain ⟨Ly,yR,sx,xE,h⟩ := h
  obtain ⟨k,u,x,rfl,rfl,kl,kr,sx',xE,du,room,G⟩ := q.wall_gift_at_w f init big clear seen Td clean calm gd old lends
    gs ET Ly yR sx xE h
  cases dir <;> simp only [roomy_w,Bool.false_eq_true,ite_false,ite_true] at room ⊢ <;> omega

/-- The band is a `Front.Frame`, with the lip on the left. -/
theorem Urgent.wall_frame_w : Front.Frame (r.L:ℤ) (r.R:ℤ) (j.s.high:ℝ) (s:ℝ) (E:ℝ) e.WMem_w e.WTie_w (e.CentreLost r v T g) e.Heft
    (e.WBorn_w r s E false) (e.WBorn_w r s E true) := by
  have ins := r.inside
  have hp : (0:ℝ) < j.s.high := by exact_mod_cast j.M.P.pos.trans_le j.M.P.ordered
  have ET' : E ≤ T := le_self_add.trans ET
  have gs' : g ≤ s := le_self_add.trans gs
  have kin (n : ℤ) : n-1 = kinOf false n := by simp only [kinOf,Bool.false_eq_true,ite_false]
  have kin' (n : ℤ) : n+1 = kinOf true n := by simp only [kinOf,ite_true]
  have tie (n : ℤ) : n = tieOf false n := by simp only [tieOf,Bool.false_eq_true,ite_false]
  have tie' (n : ℤ) : n+1 = tieOf true n := by simp only [tieOf,ite_true]
  have rear (n : ℤ) : n-1 = rearOf false n := by simp only [rearOf,Bool.false_eq_true,ite_false]
  have born {n : ℤ} {o z : ℝ} (Ln : (r.L:ℤ) ≤ n) (nR : n < r.R) (so : (s:ℝ) ≤ o) (oz : o ≤ z) (zE : z ≤ E)
      (gone : ¬e.WMem_w n o) (live : e.WMem_w n z) : ∃ x, o < x ∧ x ≤ z ∧ (∀ u, x ≤ u → u ≤ z → e.WMem_w n u) ∧
      (∀ u < x, ∃ y', u ≤ y' ∧ y' < x ∧ ¬e.WMem_w n y') ∧ (e.WBorn_w r s E false n x ∨ e.WBorn_w r s E true n x) := by
    obtain ⟨x,ox,xz,run,new,h⟩ := q.wall_born_at_w f init big Td gd gs ET Ln nR so oz zE gone live
    exact ⟨x,ox,xz,run,new,h.imp (fun h => ⟨Ln,nR,so.trans_lt ox,xz.trans zE,h⟩)
      (fun h => ⟨Ln,nR,so.trans_lt ox,xz.trans zE,h⟩)⟩
  constructor
  · rintro y t w ⟨k,t,w,rfl,rfl,rfl,h,gw⟩
    exact ⟨by exact_mod_cast h.lo,by exact_mod_cast h.hi⟩
  · rintro y t w ⟨k,t,w,rfl,rfl,rfl,h,gw⟩ u tu uw
    obtain ⟨u,rfl⟩ := real_date tu
    refine .inl (mem_iff.mpr ?_)
    unfold member
    rw [h.act.held u (by exact_mod_cast tu) (by exact_mod_cast uw)]
    exact h.live
  · intro n y z Ln nR sy yz zE live gone
    obtain ⟨k,rfl⟩ : ∃ k : ℕ, n = k := ⟨n.toNat,by omega⟩
    have on : k < j.s.Q := by omega
    obtain ⟨y,rfl⟩ := real_date sy
    obtain ⟨z,rfl⟩ := real_date yz
    have gy : g ≤ y := gs'.trans (by exact_mod_cast sy)
    obtain ⟨t,w,h,yw,wz,all⟩ := q.wall_loss_between_w f init big Td calm gd old (k:=k) (by omega) (by omega) gy
      (by exact_mod_cast yz) (le_trans (by exact_mod_cast zE) ET') ((wmem_iff_w on).mp live)
      (fun m => gone ((wmem_iff_w on).mpr m))
    refine ⟨t,w,⟨k,t,w,rfl,rfl,rfl,h,gy.trans_lt yw⟩,by exact_mod_cast yw,by exact_mod_cast wz,fun u yu uw => ?_⟩
    obtain ⟨u,rfl⟩ := real_date yu
    exact (wmem_iff_w on).mpr (all u ⟨by exact_mod_cast yu,by exact_mod_cast uw⟩)
  · exact fun a b c d e' f' g' => born a b c d e' f' g'
  · exact fun n z => heft_cap
  · intro n o y z Ln nR so oy yz zE gone stay
    obtain ⟨x,ox,xy,run,-,h⟩ := born Ln nR so oy.le (yz.trans zE) gone (stay y le_rfl yz)
    have all (u) (xu : x ≤ u) (uz : u ≤ z) : e.WMem_w n u := by
      rcases le_total u y with l|l
      · exact run u xu l
      exact stay u l uz
    rcases h with h|h
    · exact (q.wall_rise_w f init big clear seen Td clean calm gd old lends gs ET Ln nR (so.trans_lt ox) xy
        (yz.trans zE) h.2.2.2.2 run).trans (q.wall_rise_w f init big clear seen Td clean calm gd old lends gs ET Ln nR
        (so.trans_lt ox) (xy.trans yz) zE h.2.2.2.2 all).symm
    exact (q.wall_rise_w f init big clear seen Td clean calm gd old lends gs ET Ln nR (so.trans_lt ox) xy
        (yz.trans zE) h.2.2.2.2 run).trans (q.wall_rise_w f init big clear seen Td clean calm gd old lends gs ET Ln nR
        (so.trans_lt ox) (xy.trans yz) zE h.2.2.2.2 all).symm
  · exact fun a b => q.wall_beyond_w seen Td gd gs ET (.inl rfl) a b
  · intro n b z a₁ a₂ c d e' h stay
    have := q.wall_rise_w (dir:=false) f init big clear seen Td clean calm gd old lends gs ET a₁ a₂ c d e'
      h.2.2.2.2 stay
    rwa [←kin] at this
  · intro n b z a₁ a₂ c d e' h stay
    rw [kin] at stay ⊢
    exact q.wall_hold_w (dir:=false) f init big clear seen Td clean calm gd old lends gs ET a₁ a₂ c d e'
      h.2.2.2.2 stay
  · intro n b a₁ a₂ c d h
    have := q.wall_firm_w (dir:=true) f init big clear seen Td clean calm gd old lends gs ET a₁ a₂ c d h.2.2.2.2
    rw [←kin',←tie'] at this
    exact this.imp_right fun x _ => x
  · intro n a w z a₁ a₂ c h d e' f' mate links loads gone
    have lk : ∀ u, a ≤ u → u < w → (inner r false n → e.WTie_w (rearOf false n) u) ∧ e.WTie_w (tieOf false n) u := by
      intro u x y
      rw [←rear,←tie]
      exact ⟨fun h => (links u x y).1 (by simpa only [inner,Bool.false_eq_true,ite_false] using h),(links u x y).2⟩
    rw [kin] at mate
    refine (q.wall_fate_w (dir:=false) f init big clear seen Td clean calm gd old lends gs ET a₁ a₂ c d e' f'
      h.2.2.2.2 mate lk (fun u x y => ?_) (fun u x y => ?_)).2
    · rw [←kin]; exact loads u x y
    rw [←tie]; exact gone u x y
  intro n a w b a₁ a₂ c h d e' f' mate links loads gone
  have lk : ∀ u, a ≤ u → u < w → (inner r false n → e.WTie_w (rearOf false n) u) ∧ e.WTie_w (tieOf false n) u := by
    intro u x y
    rw [←rear,←tie]
    exact ⟨fun h => (links u x y).1 (by simpa only [inner,Bool.false_eq_true,ite_false] using h),(links u x y).2⟩
  rw [kin] at mate
  refine fun h' => q.wall_barren_w (dir:=false) f init big clear seen Td clean calm gd old lends gs ET a₁ a₂ c d e' f'
    h.2.2.2.2 mate lk (fun u x y => ?_) (fun u x y => ?_) h'.2.2.2.2
  · rw [←kin]; exact loads u x y
  rw [←tie]; exact gone u x y

/-- The band is a `Front.Frame`, with the lip on the right, mirrored. -/
theorem Urgent.wall_frame_flip_w : Front.Frame (1-(r.R:ℤ)) (1-(r.L:ℤ)) (j.s.high:ℝ) (s:ℝ) (E:ℝ) (fun m => e.WMem_w (-m))
    (fun m => e.WTie_w (1-m)) (fun y => e.CentreLost r v T g (-y)) (fun m => e.Heft (-m)) (fun m => e.WBorn_w r s E true (-m))
    (fun m => e.WBorn_w r s E false (-m)) := by
  have F := q.wall_frame_w f init big clear seen Td clean calm gd old lends gs ET
  have kin (n : ℤ) : -(n-1) = kinOf true (-n) := by simp only [kinOf,ite_true]; ring
  have kin' (n : ℤ) : -(n+1) = kinOf false (-n) := by simp only [kinOf,Bool.false_eq_true,ite_false]; ring
  have tie (n : ℤ) : 1-n = tieOf true (-n) := by simp only [tieOf,ite_true]; ring
  have tie' (n : ℤ) : 1-(n+1) = tieOf false (-n) := by simp only [tieOf,Bool.false_eq_true,ite_false]; ring
  have rear (n : ℤ) : 1-(n-1) = rearOf true (-n) := by simp only [rearOf,ite_true]; ring
  constructor
  · intro n t w d
    have := F.band d
    omega
  · exact fun d => F.stay d
  · exact fun a b => F.gone (by omega) (by omega)
  · intro n o z a b c d e' f' g'
    obtain ⟨x,h₁,h₂,h₃,h₄,h₅⟩ := F.born (n:=-n) (by omega) (by omega) c d e' f' g'
    exact ⟨x,h₁,h₂,h₃,h₄,h₅.symm⟩
  · exact fun n z => heft_cap
  · exact fun a b => F.same (by omega) (by omega)
  · intro z a b
    exact q.wall_beyond_w seen Td gd gs ET (.inr (by ring)) a b
  · intro n b z a₁ a₂ c d e' h stay
    simp only [kin]
    exact q.wall_rise_w f init big clear seen Td clean calm gd old lends gs ET (by omega) (by omega) c d e'
      h.2.2.2.2 stay
  · intro n b z a₁ a₂ c d e' h stay
    simp only [kin] at stay ⊢
    exact q.wall_hold_w f init big clear seen Td clean calm gd old lends gs ET (by omega) (by omega) c d e'
      h.2.2.2.2 stay
  · intro n b a₁ a₂ c d h
    simp only [kin',tie']
    exact (q.wall_firm_w f init big clear seen Td clean calm gd old lends gs ET (by omega) (by omega) c d
      h.2.2.2.2).imp_right fun x _ => x
  · intro n a w z a₁ a₂ c h d e' f' mate links loads gone
    have lk : ∀ u, a ≤ u → u < w → (inner r true (-n) → e.WTie_w (rearOf true (-n)) u) ∧ e.WTie_w (tieOf true (-n)) u := by
      intro u x y
      rw [←rear,←tie]
      exact ⟨fun h => (links u x y).1 (by simp only [inner,ite_true] at h; omega),(links u x y).2⟩
    simp only [kin] at mate
    refine (q.wall_fate_w (dir:=true) f init big clear seen Td clean calm gd old lends gs ET (by omega) (by omega)
      c d e' f' h.2.2.2.2 mate lk (fun u x y => ?_) (fun u x y => ?_)).2
    · rw [←kin]; exact loads u x y
    rw [←tie]; exact gone u x y
  intro n a w b a₁ a₂ c h d e' f' mate links loads gone
  have lk : ∀ u, a ≤ u → u < w → (inner r true (-n) → e.WTie_w (rearOf true (-n)) u) ∧ e.WTie_w (tieOf true (-n)) u := by
    intro u x y
    rw [←rear,←tie]
    exact ⟨fun h => (links u x y).1 (by simp only [inner,ite_true] at h; omega),(links u x y).2⟩
  simp only [kin] at mate
  refine fun h' => q.wall_barren_w (dir:=true) f init big clear seen Td clean calm gd old lends gs ET (by omega)
    (by omega) c d e' f' h.2.2.2.2 mate lk (fun u x y => ?_) (fun u x y => ?_) h'.2.2.2.2
  · rw [←kin]; exact loads u x y
  rw [←tie]; exact gone u x y
end
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
