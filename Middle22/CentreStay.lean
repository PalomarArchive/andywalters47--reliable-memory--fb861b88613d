module

public import Middle22.ElderStill
public import Middle22.MarkRun
public import Finish.Sweep
public import Short22.EarlyRow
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

/-! No member of the band retires once the band is tied to the outside. Only the member on the centre can end its
work period by leaving. Along links the ages do not grow away from the centre, so the lip it is tied to would stand
near the last age as well, but the lips are young. So one date about 26000 dwells after dawn is late enough. -/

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

/-- A marked band member in its last two ages has no long run of marks behind it: the run would reach a lip near the last
age and marked, but the lips are young or unmarked. No tie is needed. -/
theorem Urgent.no_run (q : e.Urgent i v c b) (_f : funded j.s) (big : 400000000 ≤ p.plan.R) (lane : e.Bay r)
    (seen : e.planted r c t) (lo : dawn j v ≤ t+2*j.s.high) (hi : t ≤ v+60000000*j.s.high) (kl : r.L ≤ k) (kr : k < r.R)
    (old : j.s.U ≤ (j.data (Seventeen.baseAt j.A e.y k) t).core.val.age.val+2)
    (mem : member j.A (Seventeen.baseAt j.A e.y k) t)
    (doom : (j.data (Seventeen.baseAt j.A e.y k) t).core.val.doomed = true) (side : Bool)
    (way : if !side then center j.s ≤ (j.data (Seventeen.baseAt j.A e.y k) t).core.val.addr.val
      else (j.data (Seventeen.baseAt j.A e.y k) t).core.val.addr.val ≤ center j.s)
    (run : ((j.data (Seventeen.baseAt j.A e.y k) t).doomDepth (!side)).val = healSpan) : False := by
  have ll := lane.l
  have hh := lane.h
  have thin : r.R ≤ r.L+21 := by
    have := r.middle (by omega) (by omega)
    unfold delta at this
    omega
  have size : 1000 ≤ j.s.Q := by have := Stage.settled_width j big; omega
  have shape : j.s.U = j.s.stop+4*j.s.Q := rfl
  have pos : (0:Time) ≤ j.s.high := zero_le
  have ct : c+1000*j.s.high ≤ t := by
    have cv : c ≤ v := (le_self_add.trans q.land.near.le).trans q.land.drySide.le
    refine le_of_add_le_add_right (a:=2*j.s.high) (le_trans (le_trans (add_le_add_left (add_le_add_left cv _) _) ?_) lo)
    unfold dawn
    rw [add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) pos) _
  have start : v+5654*j.s.high+100*j.s.high ≤ t := by
    refine le_of_add_le_add_right (a:=2*j.s.high) (le_trans ?_ lo)
    unfold dawn
    rw [add_assoc,add_assoc,←add_mul,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) pos) _
  obtain ⟨n,small,m,on,out,site⟩ : ∃ n : ℕ, n ≤ 21 ∧ ∃ m : ℕ, m < j.s.Q ∧ (m < r.L ∨ r.R ≤ m) ∧
      ∀ l : ℕ, l ≤ n → ∃ o : ℕ, o < j.s.Q ∧ Seventeen.baseAt j.A e.y k+(l:ℤ)*(sign (!side)*j.A.M.B) =
        Seventeen.baseAt j.A e.y o ∧ (l = n → o = m) := by
    cases side
    · refine ⟨r.R-k,by omega,r.R,by omega,.inr le_rfl,fun l hl => ⟨k+l,by omega,?_,by omega⟩⟩
      change e.y+(k:ℤ)*j.s.B+(l:ℤ)*((1:ℤ)*j.s.B) = e.y+((k+l:ℕ):ℤ)*j.s.B
      push_cast; ring
    refine ⟨k+1-r.L,by omega,r.L-1,by omega,.inl (by omega),fun l hl => ⟨k-l,by omega,?_,by omega⟩⟩
    change e.y+(k:ℤ)*j.s.B+(l:ℤ)*((-1:ℤ)*j.s.B) = e.y+((k-l:ℕ):ℤ)*j.s.B
    rw [Nat.cast_sub (by omega)]; ring
  have span : (n:Time)*(2*j.A.M.P.upper) ≤ 42*j.s.high := by
    have : (n:Time) ≤ 21 := by exact_mod_cast small
    calc (n:Time)*(2*j.A.M.P.upper) ≤ 21*(2*j.A.M.P.upper) := mul_le_mul_of_nonneg_right this zero_le
      _ = 42*j.s.high := by change 21*(2*j.s.high) = _; ring
  obtain ⟨u,ut,tu,live,age,-,hot⟩ := run_far (j:=j) (dir:=!side) n (by omega) (x:=Seventeen.baseAt j.A e.y k) (t:=t)
    (fun l hl u hu ut => by
      obtain ⟨o,oQ,eq,-⟩ := site l hl.le
      rw [eq]
      have near₀ : t ≤ u+42*j.s.high := by
        refine hu.trans (add_le_add_right (le_trans (mul_le_mul_of_nonneg_right ?_ zero_le) span) _)
        exact_mod_cast hl.le
      have rows := first_tests q.hit q.room oQ (ut.trans hi)
      have lowu : v+23*j.s.high+j.s.high ≤ u := by
        refine le_of_add_le_add_right (a:=42*j.s.high) (le_trans ?_ near₀)
        refine le_trans (le_of_eq ?_) (le_trans (add_le_add_right (mul_le_mul_of_nonneg_right
          (by norm_num : (66:Time) ≤ 5654) pos) v) (le_self_add.trans start))
        ring
      intro w wu uw
      have lw : v+23*j.s.high ≤ w := le_of_add_le_add_right (lowu.trans uw.le)
      exact rows.test _ (.inl rfl) w (lw.trans_lt (lt_add_of_pos_right _ (mul_pos (by norm_num)
        (j.M.P.pos.trans_le j.M.P.ordered)))) wu)
    (by
      have : ((n:Time)+1)*(2*j.A.M.P.upper) ≤ 100*j.s.high := by
        rw [add_mul,one_mul]
        refine (add_le_add_left span _).trans (le_trans (le_of_eq (?_ : _ = 44*j.s.high))
          (mul_le_mul_of_nonneg_right (by norm_num) pos))
        change 42*j.s.high+2*j.s.high = _
        ring
      exact this.trans (le_add_self.trans start))
    mem doom (by omega) way (by
      rw [show ((j.data (Seventeen.baseAt j.A e.y k) t).doomDepth (!side)).val = healSpan from run]
      unfold healSpan delta; omega)
  obtain ⟨o,-,eq,om⟩ := site n le_rfl
  rw [eq,om rfl] at age hot
  have near₀ : t ≤ u+42*j.s.high := tu.trans (add_le_add_right span _)
  have cu : c ≤ u := le_of_add_le_add_right (a:=1000*j.s.high) (ct.trans (near₀.trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) pos) _)))
  have young := q.long_young lane.cover ⟨on,out⟩ ⟨cu,(ut.trans hi).trans q.room.le⟩ (ut.trans hi)
    (fun k' o' x h => seen k' o' x ⟨h.1,h.2.trans ut⟩)
  rcases q.exterior_calm lane.cover ⟨on,out⟩ ⟨cu,(ut.trans hi).trans q.room.le⟩
    (fun k' o' x h => seen k' o' x ⟨h.1,h.2.trans ut⟩) with still|⟨_,pale⟩
  swap
  · exact Bool.false_ne_true (pale.symm.trans hot)
  rw [on_still still] at young
  change (j.data (Seventeen.baseAt j.A e.y m) u).core.val.age.val+4*j.s.Q < j.s.U at young
  omega

/-- A band member on an exit site at its last age has no long run of marks behind it. -/
theorem Urgent.no_expelled (q : e.Urgent i v c b) (f : funded j.s) (big : 400000000 ≤ p.plan.R) (lane : e.Bay r)
    (seen : e.planted r c t) (lo : dawn j v ≤ t+2*j.s.high) (hi : t ≤ v+60000000*j.s.high) (kl : r.L ≤ k) (kr : k < r.R)
    (old : (j.data (Seventeen.baseAt j.A e.y k) t).core.val.age.val = j.s.U-1) :
    ¬Control.expelled (j.readControl (Seventeen.baseAt j.A e.y k) t) := by
  rintro ⟨mem,doom,-,side,⟨-,match',-⟩,closer,run⟩
  have next : ((Control.cells (j.readControl (Seventeen.baseAt j.A e.y k) t)).side side).addr.val =
      (j.data (Seventeen.baseAt j.A e.y k) t).core.val.addr.val + sign side := match'.next
  have way : if !side then center j.s ≤ (j.data (Seventeen.baseAt j.A e.y k) t).core.val.addr.val
      else (j.data (Seventeen.baseAt j.A e.y k) t).core.val.addr.val ≤ center j.s := by
    unfold Thirteen.ahead centerDist at closer
    rw [next] at closer
    change |(j.data (Seventeen.baseAt j.A e.y k) t).core.val.addr.val+sign side-center j.s| <
      |(j.data (Seventeen.baseAt j.A e.y k) t).core.val.addr.val-center j.s| at closer
    generalize (j.data (Seventeen.baseAt j.A e.y k) t).core.val.addr.val = A at closer ⊢
    cases side <;> simp only [sign,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_true,ite_false] at closer ⊢
    · by_contra! far
      rw [abs_of_nonpos (by omega),abs_of_neg (by omega)] at closer
      omega
    by_contra! far
    rw [abs_of_nonneg (by omega),abs_of_pos (by omega)] at closer
    omega
  exact q.no_run f big lane seen lo hi kl kr (by rw [old]; omega) mem doom side way run

/-- A band member does not leave at its last age: at the center its last call kept a mark, so it read a long run. -/
theorem Urgent.centre_young (q : e.Urgent i v c b) (f : funded j.s) (big : 400000000 ≤ p.plan.R) (lane : e.Bay r)
    (seen : e.planted r c t) (lo : dawn j v ≤ t) (hi : t ≤ v+60000000*j.s.high) (kl : r.L ≤ k) (kr : k < r.R)
    (mem : member j.A (Seventeen.baseAt j.A e.y k) t) : ¬e.centreOrder k t := by
  rintro ⟨doom,age,out⟩
  have same := j.fields.actor (j.h (Seventeen.baseAt j.A e.y k) t)
  have old : (j.data (Seventeen.baseAt j.A e.y k) t).core.val.age.val = j.s.U-1 :=
    (congrArg (fun c => c.age.val) same).symm.trans age
  have mark : (j.data (Seventeen.baseAt j.A e.y k) t).core.val.doomed = true :=
    (congrArg (fun c => c.doomed) same).symm.trans doom
  rcases out with site|out
  swap
  · exact q.no_expelled f big lane seen (lo.trans le_self_add) hi kl kr old out
  have spot : (j.data (Seventeen.baseAt j.A e.y k) t).core.val.addr.val = center j.s :=
    (congrArg (fun c => c.addr.val) same).symm.trans site
  have on : k < j.s.Q := kr.trans_le r.inside
  have more {m n : Time} (h : m ≤ n) : m*j.s.high ≤ n*j.s.high := mul_le_mul_of_nonneg_right h zero_le
  have far : v+51200*j.s.high ≤ t := lo
  have up₀ : 0 < j.A.M.P.upper := j.M.P.pos.trans_le j.M.P.ordered
  have view₀ : viewed j.A (Seventeen.baseAt j.A e.y k) t := by
    intro w wt tw
    have low : v+23*j.s.high ≤ w := by
      refine le_of_add_le_add_right (a:=j.s.high) (le_trans ?_ tw.le)
      refine le_trans ?_ far
      rw [add_assoc]
      refine add_le_add_right ?_ _
      calc 23*j.s.high+j.s.high = 24*j.s.high := by ring
        _ ≤ _ := more (by norm_num)
    exact (first_tests q.hit q.room on hi).test _ (.inl rfl) w
      (low.trans_lt (lt_add_of_pos_right _ (mul_pos (by norm_num) up₀))) wt
  have warm : j.A.M.P.upper ≤ t := by
    refine le_trans ?_ (le_add_self.trans far)
    exact (one_mul j.s.high).symm.le.trans (more (show (1:Time) ≤ 51200 by norm_num))
  have live : (j.A.F (j.A.h (Seventeen.baseAt j.A e.y k) t)).kind.live := by
    rw [show (j.A.F (j.A.h (Seventeen.baseAt j.A e.y k) t)).kind = .member from mem]; trivial
  obtain ⟨w,wt,tw,made⟩ := recent_input j.ground view₀ live warm
  have act : Control.Follows (j.readControl (Seventeen.baseAt j.A e.y k) w) (j.data (Seventeen.baseAt j.A e.y k) t) :=
    j.physical (atTime j.A.h w) _ _ made
  have room := (Seventeen.decision_room j.s).2
  have size := (stages j.s).1
  have shape : j.s.U = j.s.stop+4*j.s.Q := rfl
  obtain ⟨here,place,mark',age'⟩ := mark_kept act mem mark (by rw [old]; omega)
  rw [old] at age'
  change j.s.U-1 ≤ (j.data (Seventeen.baseAt j.A e.y k) w).core.val.age.val+1 at age'
  have kept := (mark_out act here mem (by
    change j.s.U < (j.data (Seventeen.baseAt j.A e.y k) w).core.val.age.val+7*j.s.Q
    omega) (by
    change (j.data (Seventeen.baseAt j.A e.y k) w).core.val.age.val ≠ j.s.process
    omega) mark).2
  have spot' : (j.data (Seventeen.baseAt j.A e.y k) w).core.val.addr.val = center j.s :=
    (congrArg (fun a => a.val) place).trans spot
  have full : ∃ d, ((j.data (Seventeen.baseAt j.A e.y k) w).doomDepth d).val = healSpan := by
    by_contra none
    push Not at none
    refine kept (.inr ⟨here,?_,spot',none⟩)
    change j.s.U ≤ (j.data (Seventeen.baseAt j.A e.y k) w).core.val.age.val+2
    omega
  obtain ⟨d,run⟩ := full
  refine q.no_run f big lane (fun k' o x h => seen k' o x ⟨h.1,h.2.trans wt.le⟩) (lo.trans tw.le) (wt.le.trans hi) kl kr
    (by omega) here mark' (!d) ?_ (by rw [Bool.not_not]; exact run)
  split
  · exact spot'.ge
  exact spot'.le

/-- No original band member retires later than 26000 dwells after dawn. -/
theorem Urgent.loyal (q : e.Urgent i v c b) (f : funded j.s) (big : 400000000 ≤ p.plan.R)
    (lane : e.Bay r) (seen : e.planted r c (dusk55 j v)) :
    e.centreUnretired r v (dawn j v+26000*j.s.high) (dusk55 j v) := by
  intro k t w kl kr gw wd org act bad
  have tw : t < w := act.before
  have td : t ≤ dusk55 j v := tw.le.trans wd
  have dt : dawn j v ≤ t := by
    refine le_of_lt (lt_of_add_lt_add_right (a:=j.s.high) (lt_of_le_of_lt ?_ (gw.trans act.short)))
    exact add_le_add_right (le_mul_of_one_le_left zero_le (by norm_num)) _
  exact q.centre_young f big lane (fun k o z h => seen k o z ⟨h.1,h.2.trans td⟩) dt (td.trans (dusk_room55 j v))
    kl kr (org.2.2.2 t ⟨dt,tw⟩) bad

/-- A free slot in every bay, from the support rule and the dry clock alone. -/
theorem Urgent.bay_still_lent (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (lane : e.Bay r) (out : e.planted r a (GTargets.lastDate55 j v)) (lends : j.Lends)
    (dry : e.settledDry r (dawn j v) (dusk55 j v)) : ∃ n, 1 ≤ n ∧ n ≤ 54 ∧ e.Still r a v n := by
  have dl : dusk55 j v ≤ GTargets.lastDate55 j v := (dusk_last55 j v) ▸ le_self_add
  refine q.bay_still_of_lends f init big lane out lends dry (g:=dawn j v+26000*j.s.high) ?_ ?_
    (q.loyal f big lane (fun k o z y => out k o z ⟨y.1,y.2.trans dl⟩))
  · exact add_le_add_right (le_mul_of_one_le_left zero_le (by norm_num)) _
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.bay_still_lent
