module

public import Short22.AgeLateA
public import Aperture22.Result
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


/-- A member at a band pitch of a swept band is own. -/
theorem swept_native {α β : Time} (clean : j.Swept e.y r α β) (lo : α ≤ t) (hi : t ≤ β) (kl : r.L ≤ k) (kr : k < r.R)
    (on : k < j.s.Q) (mem : member j.A (Seventeen.baseAt j.A e.y k) t) : e.Own k t := by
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
  (clear : e.nearClear r) (seen : e.planted r c (dusk j v)) {lo hi : ℕ}
include q f init big clear seen

/-- The age of an own member at its birth after v+140. -/
theorem Urgent.refill_birth (hiQ : hi < j.s.Q) (endL : lo = 0 ∨ flank (j:=j) r lo)
    (endR : hi+1 = j.s.Q ∨ flank (j:=j) r hi)
    (close : ∀ {y z t u}, hitAt j.s j.L j.h e.y e.a false y t → hitAt j.s j.L j.h e.y e.a false z u →
      |y-z| < 11*(j.s.B:ℤ)+2*((j.s.B:ℤ)/10)-(j.s.B:ℤ)/2)
    (span : hi ≤ lo+43) (kl : lo ≤ k) (kh : k ≤ hi) (inL : lo = 0 ∨ lo < k) (inR : hi+1 = j.s.Q ∨ k < hi)
    (x0 : v+200*j.s.high ≤ x) (xd : x ≤ dusk j v)
    (born : Restored j.A (Seventeen.baseAt j.A e.y k) dir u x s) (own : e.Own k x) :
    Safe j.s 9100000060 (spot j (Seventeen.baseAt j.A e.y k) x).age.on := by
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have on : k < j.s.Q := by omega
  have x140 : v+140*j.s.high ≤ x := (stride (by norm_num) v).trans x0
  have x6 : x ≤ v+60000000*j.s.high := xd.trans (dusk_room j v)
  have bx : b ≤ x := q.land.drySide.le.trans (le_self_add.trans x0)
  by_cases ns : e.sore k
  swap
  · exact (q.late_safe f init big clear seen hiQ endL endR close span kl kh ns x140 xd own).mono (by omega)
  obtain ⟨off,downer⟩ := q.own_donor f on ((stride (by norm_num) v).trans x0) x6 born own
  have on' := walk_on on off
  have inside : if dir then k < hi else lo < k := by
    cases dir <;> simp only [onward,Bool.false_eq_true,ite_false,ite_true] at off ⊢ <;> omega
  have dl : lo ≤ Support.walk dir k 1 ∧ Support.walk dir k 1 ≤ hi := by
    cases dir <;> simp only [Support.walk,Bool.false_eq_true,ite_false,ite_true] at inside ⊢ <;> omega
  have ux := born.before
  have x23 : v+23*j.s.high < x := lt_of_lt_of_le
    (add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num : (23:Time) < 200) pos) _) x0
  obtain ⟨prun,meet⟩ := born.parent j.ground (j.protocol f) (first_tests q.hit q.room on x6) x23 le_rfl
  rw [beside_walk off] at prun meet
  have dx : member j.A (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) x := prun.live x ⟨ux.le,le_rfl⟩
  have sib : siblings (spot j (Seventeen.baseAt j.A e.y k) x)
    (spot j (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) x) dir := meet
  have r1 : round j.s.U 1 (spot j (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) x).age.on
      (spot j (Seventeen.baseAt j.A e.y k) x).age.on := by
    have near₀ := Stage.near_on (sibling_offset sib)
    unfold round; omega
  by_cases fl : flank (j:=j) r (Support.walk dir k 1)
  · exact ((q.flank_late clear seen fl bx xd).2.step (on_lt (spot j _ x).age) (on_lt (spot j _ x).age) r1).mono
      (by omega)
  by_cases sd : e.sore (Support.walk dir k 1)
  swap
  · have u24 : v+24*j.s.high ≤ u := by
      refine le_of_add_le_add_right (a:=j.s.high) (le_trans ?_ (x0.trans born.short.le))
      rw [add_assoc,←add_one_mul]
      exact stride (by norm_num) v
    have far88 : u+j.s.high < u+88*j.s.high := add_lt_add_right (lt_mul_of_one_lt_left pos (by norm_num)) _
    have downx := (q.own_move f on' u24 ux.le (born.short.trans far88) x6 (own_iff.mp downer).1 dx).mp downer
    exact ((q.late_safe f init big clear seen hiQ endL endR close span dl.1 dl.2 sd x140 xd downx).step
      (on_lt (spot j _ x).age) (on_lt (spot j _ x).age) r1).mono (by omega)
  rcases q.late_reach f hiQ endL endR close kl kh inside x140 x6 born own sd fl with safe|
    ⟨m,y,ml,mh,-,good,-,yx,xy,owny,r60⟩
  · exact safe.mono (by omega)
  have y140 : v+140*j.s.high ≤ y := by
    refine le_of_add_le_add_right (a:=60*j.s.high) (le_trans (le_of_eq ?_) (x0.trans xy))
    ring
  have yd := yx.le.trans xd
  have ym : Safe j.s 9100000000 (spot j (Seventeen.baseAt j.A e.y m) y).age.on := by
    by_cases flm : flank (j:=j) r m
    · exact (q.flank_late clear seen flm (q.land.drySide.le.trans (le_self_add.trans y140)) yd).2.mono (by omega)
    exact q.late_safe f init big clear seen hiQ endL endR close span ml mh (good.resolve_right flm) y140 yd owny
  exact ym.step (on_lt (spot j _ y).age) (on_lt (spot j _ x).age) r60

/-- `calm` for a refill that is own at its birth: it never has the age U-2Q, so it is unforged. -/
theorem Urgent.refill_calm (Td : T ≤ dusk j v) (_hiQ : hi < j.s.Q) (_endL : lo = 0 ∨ flank (j:=j) r lo)
    (_endR : hi+1 = j.s.Q ∨ flank (j:=j) r hi)
    (_close : ∀ {y z t u}, hitAt j.s j.L j.h e.y e.a false y t → hitAt j.s j.L j.h e.y e.a false z u →
      |y-z| < 11*(j.s.B:ℤ)+2*((j.s.B:ℤ)/10)-(j.s.B:ℤ)/2)
    (_span : hi ≤ lo+43) (_kl : lo ≤ k) (_kh : k ≤ hi) (_inL : lo = 0 ∨ lo < k) (_inR : hi+1 = j.s.Q ∨ k < hi)
    (hw : w ≤ T) (h : e.Refill v k a t w) (_own : e.Own k a) : h.unforged := by
  intro z hz bad
  obtain ⟨dir,u,born⟩ := h.born
  have zw : z ≤ w := hz.2.trans h.act.before.le
  have a200 : v+200*j.s.high ≤ a := (stride (by norm_num) v).trans h.after.le
  have wd := hw.trans Td
  have ad : a ≤ dusk j v := (h.run.first.trans h.act.before.le).trans wd
  have short : z ≤ a+((60000000:ℕ):Time)*j.s.high := by
    refine (zw.trans wd).trans ?_
    unfold dusk
    refine (add_le_add_left (le_self_add.trans a200) _).trans ?_
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  exact refill_open born.born (h.run.until hz.1 hz.2) short q.core.size bad.1 bad.2
end

section
variable (span : HitTwelve) (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth)
  (big : 400000000 ≤ p.plan.R) (clear : e.nearClear r) (seen : e.planted r c (dusk j v)) (Td : T ≤ dusk j v)
  (clean : j.Swept e.y r (eve j v) T)
include span q f init big clear seen Td clean

/-- `calm` for a band that reaches the right end of the row. -/
theorem Urgent.calm_right (hR : r.R = j.s.Q) (LR : r.L < r.R) (size : r.R ≤ r.L+42) (roomL : 1 ≤ r.L)
    (kl : r.L ≤ k) (kr : k < r.R) (hw : w ≤ T) (h : e.Refill v k a t w) : h.unforged :=
  by
  have fl : flank (j:=j) r (r.L-1) := ⟨by omega,.inl (by omega)⟩
  have aT : a ≤ T := (h.run.first.trans h.act.before.le).trans hw
  exact q.refill_calm f init big clear seen Td (lo:=r.L-1) (hi:=j.s.Q-1) (by omega) (.inr fl) (.inl (by omega))
    (fun A D => span e A D) (by omega) (by omega) (by omega) (.inr (by omega)) (.inl (by omega)) hw h
    (swept_native clean ((eve_dawn j v).trans h.after.le) aT kl kr (by omega) (h.run.live a ⟨le_rfl,h.run.first⟩))

/-- `calm` for a band that reaches the left end of the row. -/
theorem Urgent.calm_left (hL : r.L = 0) (size : r.R ≤ r.L+42) (roomR : r.R < j.s.Q)
    (kl : r.L ≤ k) (kr : k < r.R) (hw : w ≤ T) (h : e.Refill v k a t w) : h.unforged :=
  by
  have fl : flank (j:=j) r r.R := ⟨roomR,.inr le_rfl⟩
  have aT : a ≤ T := (h.run.first.trans h.act.before.le).trans hw
  exact q.refill_calm f init big clear seen Td (lo:=0) (hi:=r.R) roomR (.inl rfl) (.inr fl)
    (fun A D => span e A D) (by omega) (by omega) kr.le (.inl rfl) (.inr kr) hw h
    (swept_native clean ((eve_dawn j v).trans h.after.le) aT kl kr (by omega) (h.run.live a ⟨le_rfl,h.run.first⟩))
end
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
