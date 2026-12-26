module

public import Bind22.AgeLateA
public import Bind22.Span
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

/-! `calm` and the charge for the losses of an end band, from the twelve-body bound on the strikes. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen Support
open Gacs.Paper.Frontier.GTargets (HitTwelve)
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k l m n : ℕ} {a b c g o s t u v w x z E T : Time}
  {e : j.RecoveryWindow} {r : Rims j.s} {dir side : Bool}

/-- The sore pitches lie within 20 consecutive pitches. -/
theorem sore_twelve (span : HitTwelve) (hk : e.sore k) (hl : e.sore l) : l ≤ k+19 :=
  sore_span (fun A D => span e A D) hk hl

/-- The scarred pitches lie within 18 consecutive pitches. -/
theorem scar_twelve (span : HitTwelve) (hk : e.scar k) (hl : e.scar l) : l ≤ k+17 :=
  Gacs.Paper.Frontier.GTargets.scar_span span e hk hl

/-- At most 18 pitches are scarred: all lie in one run of 18. -/
theorem scar_window (span : HitTwelve) (e : j.RecoveryWindow) : ∃ m, ∀ k, e.scar k → m ≤ k ∧ k ≤ m+17 := by
  by_cases ex : ∃ k, e.scar k
  · refine ⟨Nat.find ex,fun k hk => ⟨Nat.find_min' ex hk,scar_twelve span (Nat.find_spec ex) hk⟩⟩
  exact ⟨0,fun k hk => (ex ⟨k,hk⟩).elim⟩

/-- At most 20 pitches are sore: all lie in one run of 20. -/
theorem sore_window (span : HitTwelve) (e : j.RecoveryWindow) : ∃ m, ∀ k, e.sore k → m ≤ k ∧ k ≤ m+19 := by
  by_cases ex : ∃ k, e.sore k
  · refine ⟨Nat.find ex,fun k hk => ⟨Nat.find_min' ex hk,sore_twelve span (Nat.find_spec ex) hk⟩⟩
  exact ⟨0,fun k hk => (ex ⟨k,hk⟩).elim⟩

/-- A member at a band pitch of a swept band is own. -/
theorem swept_native_w {α β : Time} (clean : j.Swept e.y r α β) (lo : α ≤ t) (hi : t ≤ β) (kl : r.L ≤ k) (kr : k < r.R)
    (on : k < j.s.Q) (mem : member j.A (Seventeen.baseAt j.A e.y k) t) : e.Own_w k t := by
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have pl := member_place (legal_spot j (Seventeen.baseAt j.A e.y k) t) mem
  have h := clean t ⟨lo,hi⟩ k kl kr (Seventeen.baseAt j.A e.y k) (by
    rw [sub_self,abs_zero]; positivity) mem
  have eq : Fifteen.baseAt j.A ⟨Seventeen.baseAt j.A e.y k,t⟩ =
      e.y+(k:ℤ)*j.s.B-(spot j (Seventeen.baseAt j.A e.y k) t).addr.val*j.s.B := rfl
  rw [eq] at h
  generalize (spot j (Seventeen.baseAt j.A e.y k) t).addr.val = ad at pl h eq
  rcases h with h|h|h
  · exact ⟨eq.trans h,mem⟩
  · exfalso
    have : 0 < ((k:ℤ)-ad+j.s.Q)*j.s.B := mul_pos (by omega) pos
    linarith
  exfalso
  have : 0 < ((j.s.Q:ℤ)-((k:ℤ)-ad))*j.s.B := mul_pos (by omega) pos
  linarith

section
variable (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
  (clear : e.nearClear r) (seen : e.heldFlanks r c (dusk55 j v)) {lo hi : ℕ}
include q f init big clear seen

/-- The age of an own member at its birth after v+140. -/
theorem Urgent.refill_birth_w (hiQ : hi < j.s.Q) (endL : lo = 0 ∨ flank (j:=j) r lo)
    (endR : hi+1 = j.s.Q ∨ flank (j:=j) r hi)
    (close : ∀ {y z t u}, hitAt j.s j.L j.h e.y e.a false y t → hitAt j.s j.L j.h e.y e.a false z u →
      |y-z| < 11*(j.s.B:ℤ)+2*((j.s.B:ℤ)/10)-(j.s.B:ℤ)/2)
    (span : hi ≤ lo+43) (kl : lo ≤ k) (kh : k ≤ hi) (inL : lo = 0 ∨ lo < k) (inR : hi+1 = j.s.Q ∨ k < hi)
    (x0 : v+200*j.s.high ≤ x) (xd : x ≤ dusk55 j v)
    (born : Restored j.A (Seventeen.baseAt j.A e.y k) dir u x s) (own : e.Own_w k x) :
    Safe_w j.s 9100000060 (spot j (Seventeen.baseAt j.A e.y k) x).age.on := by
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have on : k < j.s.Q := by omega
  have x140 : v+140*j.s.high ≤ x := (stride (by norm_num) v).trans x0
  have x6 : x ≤ v+60000000*j.s.high := xd.trans (dusk_room55 j v)
  have bx : b ≤ x := q.land.drySide.le.trans (le_self_add.trans x0)
  by_cases ns : e.sore k
  swap
  · exact (q.late_safe_w f init big clear seen hiQ endL endR close span kl kh ns x140 xd own).mono (by omega)
  obtain ⟨off,downer⟩ := q.own_donor_w f on ((stride (by norm_num) v).trans x0) x6 born own
  have on' := walk_on_w on off
  have inside : if dir then k < hi else lo < k := by
    cases dir <;> simp only [onward,Bool.false_eq_true,ite_false,ite_true] at off ⊢ <;> omega
  have dl : lo ≤ Support.walk dir k 1 ∧ Support.walk dir k 1 ≤ hi := by
    cases dir <;> simp only [Support.walk,Bool.false_eq_true,ite_false,ite_true] at inside ⊢ <;> omega
  have ux := born.before
  have x23 : v+23*j.s.high < x := lt_of_lt_of_le
    (add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num : (23:Time) < 200) pos) _) x0
  obtain ⟨prun,meet⟩ := born.parent j.ground (j.protocol f) (first_tests q.hit q.room on x6) x23 le_rfl
  rw [beside_walk_w off] at prun meet
  have dx : member j.A (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) x := prun.live x ⟨ux.le,le_rfl⟩
  have sib : siblings (spot j (Seventeen.baseAt j.A e.y k) x)
    (spot j (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) x) dir := meet
  have r1 : round j.s.U 1 (spot j (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) x).age.on
      (spot j (Seventeen.baseAt j.A e.y k) x).age.on := by
    have near₀ := Stage.near_on (sibling_offset sib)
    unfold round; omega
  by_cases fl : flank (j:=j) r (Support.walk dir k 1)
  · exact ((q.flank_late_w clear seen fl bx xd).2.step (on_lt (spot j _ x).age) (on_lt (spot j _ x).age) r1).mono
      (by omega)
  by_cases sd : e.sore (Support.walk dir k 1)
  swap
  · have u24 : v+24*j.s.high ≤ u := by
      refine le_of_add_le_add_right (a:=j.s.high) (le_trans ?_ (x0.trans born.short.le))
      rw [add_assoc,←add_one_mul]
      exact stride (by norm_num) v
    have far88 : u+j.s.high < u+88*j.s.high := add_lt_add_right (lt_mul_of_one_lt_left pos (by norm_num)) _
    have downx := (q.own_move_w f on' u24 ux.le (born.short.trans far88) x6 (own_iff_w.mp downer).1 dx).mp downer
    exact ((q.late_safe_w f init big clear seen hiQ endL endR close span dl.1 dl.2 sd x140 xd downx).step
      (on_lt (spot j _ x).age) (on_lt (spot j _ x).age) r1).mono (by omega)
  rcases q.late_reach_w f hiQ endL endR close kl kh inside x140 x6 born own sd fl with safe|
    ⟨m,y,ml,mh,-,good,-,yx,xy,owny,r60⟩
  · exact safe.mono (by omega)
  have y140 : v+140*j.s.high ≤ y := by
    refine le_of_add_le_add_right (a:=60*j.s.high) (le_trans (le_of_eq ?_) (x0.trans xy))
    ring
  have yd := yx.le.trans xd
  have ym : Safe_w j.s 9100000000 (spot j (Seventeen.baseAt j.A e.y m) y).age.on := by
    by_cases flm : flank (j:=j) r m
    · exact (q.flank_late_w clear seen flm (q.land.drySide.le.trans (le_self_add.trans y140)) yd).2.mono (by omega)
    exact q.late_safe_w f init big clear seen hiQ endL endR close span ml mh (good.resolve_right flm) y140 yd owny
  exact ym.step (on_lt (spot j _ y).age) (on_lt (spot j _ x).age) r60
end

section
variable (span : HitTwelve) (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth)
  (big : 400000000 ≤ p.plan.R) (clear : e.nearClear r) (seen : e.heldFlanks r c (dusk55 j v)) (Td : T ≤ dusk55 j v)
  (clean : j.Swept e.y r (eve_w j v) T)
include span q f init big clear seen Td clean

/-- `calm` for a band that reaches the right end of the row. -/
theorem Urgent.calm_right_w (_ : r.R = j.s.Q) (_ : r.L < r.R) (_ : r.R ≤ r.L+42) (_ : 1 ≤ r.L)
    (_ : r.L ≤ k) (_ : k < r.R) (hw : w ≤ T) (h : e.Refill v k a t w) : h.unforged :=
  h.young q.core.size ((hw.trans Td).trans (stride (by norm_num) v))

/-- `calm` for a band that reaches the left end of the row. -/
theorem Urgent.calm_left_w (_ : r.L = 0) (_ : r.R ≤ r.L+42) (_ : r.R < j.s.Q)
    (_ : r.L ≤ k) (_ : k < r.R) (hw : w ≤ T) (h : e.Refill v k a t w) : h.unforged :=
  h.young q.core.size ((hw.trans Td).trans (stride (by norm_num) v))
end

section
variable (span : HitTwelve) (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth)
  (big : 400000000 ≤ p.plan.R) (clear : e.nearClear r) (seen : e.heldFlanks r c (dusk55 j v)) (Td : T ≤ dusk55 j v)
  (clean : j.Swept e.y r (eve_w j v) T)
  (gd : dawn j v+j.s.high ≤ g)
  (old : ∀ k t w, r.L ≤ k → k < r.R → g < w → w ≤ T → e.original v k w →
    PhysicalRead j.A (Seventeen.baseAt j.A e.y k) t w → ¬e.centreOrder k t)
  (lends : j.Lends) (gs : g+133*j.s.high ≤ s) (ET : E+40*j.s.high ≤ T)
include span q f init big clear seen Td clean gd old lends gs ET

/-- The charge for the losses of a band that reaches the right end of the row. -/
theorem Urgent.charge_right (hR : r.R = j.s.Q) (LR : r.L < r.R) (size : r.R ≤ r.L+42) (roomL : 22 ≤ r.L)
    (ties : Front.Ties (r.L:ℤ) (r.R:ℤ) (s:ℝ) (E:ℝ) e.WMem_w e.WTie_w) :
    ∃ Z : ℝ, ∀ {n t w}, e.CentreLost r v T g n t w → w+18000*j.s.high ≤ E →
      (∀ u, (s:ℝ) ≤ u → u < w → e.WMem_w n u) ∨
      (∃ m t' w', e.CentreLost r v T g m t' w' ∧ Front.Paid (s:ℝ) e.WMem_w e.Heft m w' ∧ w' ≤ w+11300*j.s.high ∧
        w ≤ w'+22900*j.s.high) ∨
      (w ≤ Z+29000*j.s.high ∧ Z ≤ w+22700*j.s.high) :=
  q.wall_right f init big clear seen Td clean
    (fun kl kr hw h => q.calm_right_w span f init big clear seen Td clean hR LR size (by omega) kl kr hw h)
    gd old lends gs ET hR LR size roomL ties

/-- The charge for the losses of a band that reaches the left end of the row, in mirrored coordinates. -/
theorem Urgent.charge_left (hL : r.L = 0) (LR : r.L < r.R) (size : r.R ≤ r.L+42) (roomR : r.R+22 ≤ j.s.Q)
    (ties : Front.Ties (r.L:ℤ) (r.R:ℤ) (s:ℝ) (E:ℝ) e.WMem_w e.WTie_w) :
    ∃ Z : ℝ, ∀ {n t w}, e.CentreLost r v T g (-n) t w → w+18000*j.s.high ≤ E →
      (∀ u, (s:ℝ) ≤ u → u < w → e.WMem_w (-n) u) ∨
      (∃ m t' w', e.CentreLost r v T g (-m) t' w' ∧ Front.Paid (s:ℝ) (fun m => e.WMem_w (-m)) (fun m => e.Heft (-m)) m w' ∧
        w' ≤ w+11300*j.s.high ∧ w ≤ w'+22900*j.s.high) ∨
      (w ≤ Z+29000*j.s.high ∧ Z ≤ w+22700*j.s.high) :=
  q.wall_left f init big clear seen Td clean
    (fun kl kr hw h => q.calm_left_w span f init big clear seen Td clean hL size (by omega) kl kr hw h)
    gd old lends gs ET hL LR size roomR ties
end
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
