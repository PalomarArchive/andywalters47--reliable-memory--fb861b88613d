module

public import Mine.NearLee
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

/-! Before the strike our row stands without a break for a hundred billion dwells, so the pitch of any other colony that
conflicts with one of our ends is empty all that time. Hence no old run of that colony stands beside our end if the end
is 22 or more pitches short of its centre, or 200 or more past it. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Seventeen.Locus Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {a b c t u v w : Time} {i k : ℕ} {x : ℤ}

/-- Our whole row stands at every date of the last hundred billion dwells before the stamp. -/
theorem Urgent.steady (q : e.Urgent k v a b) (f : funded j.s) (lo : b ≤ t+100000000000*j.s.high) (hi : t ≤ b) :
    rowOn j.r j.h e.y t := by
  have size := q.core.size
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  rcases le_total t e.u with early|late
  · refine q.first.row t early ((q.land.starts.trans lo).trans (add_le_add_right ?_ _))
    unfold settleSpan settleDwells
    refine mul_le_mul_of_nonneg_right ?_ zero_le
    exact_mod_cast (show 100000000000 ≤ min 900000000000 j.s.Q by omega)
  rcases q.land.choice with same|gone
  · obtain rfl : t = e.u := le_antisymm (hi.trans same.le) late
    exact q.first.row _ le_rfl le_self_add
  have stop : t ≤ v+60000000*j.s.high := hi.trans (q.land.drySide.le.trans le_self_add)
  refine (e.dry_end f q.core q.first ⟨late,stop.trans q.room.le⟩
    (fun w h => (q.safeAge w ⟨h.1,h.2.le.trans stop⟩).below) ?_).1
  rintro ⟨w,bad,near⟩
  have h := (e.close_by q.hit bad.2).1
  have bound : v ≤ b+18*j.s.high := by
    refine h.le.trans ((add_le_add_left (near.trans (add_le_add_left hi _)) _).trans (le_of_eq (by ring)))
  rw [←gone] at bound
  exact (lt_of_lt_of_le (add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num) pos) b) bound).false

/-- So the conflicting pitch of the other colony is empty all that time. -/
theorem Urgent.end_apart (q : e.Urgent k v a b) (f : funded j.s) {c : Bool} {O : ℤ} {n : ℕ} (diff : e.y ≠ O) (on : n < j.s.Q)
    (near : |Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)-Nineteen.place j.s O n| < (j.s.B:ℤ))
    (lo : b ≤ t+100000000000*j.s.high) (hi : t ≤ b) : ¬belonging j.A O (Nineteen.place j.s O n) t := by
  intro mem
  have size := q.core.size
  have oni : (if c then 0 else j.s.Q-1) < j.s.Q := by split <;> omega
  have row := q.steady f lo hi
  exact clash j.ok.1.1 diff near ⟨(row.2.2 _ oni).1.1,row.1.2 _ oni⟩
    (present_member (c:=j.c) (M:=j.M) rfl mem j.ground on)

/-- `near_walk` with the margin 22 that its single step needs: a member on the inner side of its centre walks inward to the pitch in conflict. -/
theorem near_walk_short (f : funded j.s) {O : ℤ} {n : ℕ} {dir : Bool} {T : Time} (on : n < j.s.Q)
    (eq : b = w+300000000000*j.s.high) (warm : 2*j.s.high ≤ w) (past : w+j.s.high < u)
    (wait : u+170000*j.s.high ≤ w+5000000000*j.s.high) (prior : ¬atIndex j.r j.h O n u)
    (reach : T ≤ w+reachSpan j.s)
    (pre : ∀ z, 25*|z-Nineteen.place j.s O n| ≤ (j.s.next.B:ℤ) → Quiet j.s j.L j.h z w (w+299999999997*j.s.high))
    (calm : ∀ l : ℕ, l ≤ 224 → Quiet j.s j.L j.h (O+((n:ℤ)-(l:ℤ)*sign dir)*j.s.B) w T)
    (edge : if dir then (n:ℤ)+22 ≤ center j.s else center j.s+22 ≤ (n:ℤ)) (size : 100000000000 ≤ j.s.Q) :
    ∀ m : ℕ, m ≤ 224 → ∀ t ≤ T, belonging j.A O (O+((n:ℤ)-(m:ℤ)*sign dir)*j.s.B) t →
      b+(m:Time)*(3205700*j.s.high) ≤ t+100000000000*j.s.high →
      ∃ z ≤ t, b ≤ z+100000000000*j.s.high ∧ belonging j.A O (Nineteen.place j.s O n) z := by
  intro m
  induction m with
  | zero =>
    intro _ t _ mem lo
    refine ⟨t,le_rfl,by simpa using lo,?_⟩
    simpa [Nineteen.place] using mem
  | succ m ih =>
    intro small t ht mem lo
    have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
    have cost : w+5000000000*j.s.high+3205700*j.s.high ≤ t := by
      refine le_of_add_le_add_right (a:=100000000000*j.s.high) (le_trans ?_ ((le_self_add).trans lo))
      rw [eq,show w+5000000000*j.s.high+3205700*j.s.high+100000000000*j.s.high = w+105003205700*j.s.high by ring]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
    obtain ⟨g,hg⟩ := exists_add_of_le (le_add_self.trans cost)
    rw [add_comm] at hg
    have low : w+5000000000*j.s.high ≤ g := by rw [hg] at cost; exact le_of_add_le_add_right cost
    have wg : w ≤ g := le_self_add.trans low
    have gt : g ≤ t := le_self_add.trans hg.ge
    let x := O+((n:ℤ)-((m+1:ℕ):ℤ)*sign dir)*j.s.B
    have next : Gap15.near j.A x dir = O+((n:ℤ)-(m:ℤ)*sign dir)*j.s.B := by
      unfold Gap15.near
      change Ten.shift x dir j.s.B = _
      unfold x
      push_cast
      cases dir <;> simp [Ten.shift,sign] <;> ring
    have seen (l : ℕ) (hl : l ≤ 224) (z : Time) (hz : z ≤ t) :
        Quiet j.s j.L j.h (O+((n:ℤ)-(l:ℤ)*sign dir)*j.s.B) w z := (calm l hl).inside le_rfl (hz.trans ht)
    have old (l : ℕ) (hl : l ≤ 224) : ∀ z ∈ Set.Icc (g+2*j.s.high) t,
        Twelve.colony (O+((n:ℤ)-(l:ℤ)*sign dir)*j.s.B)
          (atCell j.A ⟨O+((n:ℤ)-(l:ℤ)*sign dir)*j.s.B,z⟩).toHead = O →
        ¬Mature (atCell j.A ⟨O+((n:ℤ)-(l:ℤ)*sign dir)*j.s.B,z⟩) (15000000*j.s.Q) := by
      intro z hz
      refine j.quiet_old f (seen l hl z hz.2) warm ((hz.2.trans ht).trans reach) (c:=w+299999999997*j.s.high)
        ?_ pre on ?_ past ?_ prior
      · unfold Locus.reachSpan
        refine add_le_add_right (mul_le_mul_of_nonneg_right ?_ zero_le) _
        exact_mod_cast (show 299999999997 ≤ 10000000*j.s.Q by omega)
      · unfold Nineteen.place
        rw [show O+((n:ℤ)-(l:ℤ)*sign dir)*(j.s.B:ℤ)-(O+(n:ℤ)*j.s.B) = -((l:ℤ)*sign dir*j.s.B) by ring,abs_neg,
          abs_mul,abs_mul,show |sign dir| = 1 by cases dir <;> simp [sign],mul_one,Nat.abs_cast,Nat.abs_cast]
        exact mul_le_mul_of_nonneg_right (by omega) (by simp)
      refine wait.trans (le_min (low.trans (le_self_add.trans hz.1)) ?_)
      exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
    have quiet (l : ℕ) (hl : l ≤ 224) := Quiet.inside (seen l hl t le_rfl) wg le_rfl
    have ready := warm.trans wg
    have spot : addrAt j.A ⟨x,t⟩ = (n:ℤ)-((m+1:ℕ):ℤ)*sign dir :=
      (matchPitch (c:=atCell j.A ⟨x,t⟩) (y:=x) (o:=O) rfl mem.1 0 (by ring)).trans (add_zero _)
    obtain ⟨z,zl,zh,got⟩ := near_inward_step (dir:=dir) (o:=O) (x:=x) (a:=g) (t:=t) (j.protocol f) j.writes j.orders
      (j.quiet_column (quiet (m+1) small) ready)
      (by rw [next]; exact j.quiet_column (quiet m (by omega)) ready)
      (fun z hz => j.quiet_see (quiet (m+1) small) ready hz.1 hz.2)
      (by rw [next]; exact fun z hz => j.quiet_see (quiet m (by omega)) ready hz.1 hz.2)
      (old (m+1) small) (by rw [next]; exact old m (by omega)) mem
      (by
        change if dir then addrAt j.A ⟨x,t⟩+22 ≤ center j.s else center j.s+22 ≤ addrAt j.A ⟨x,t⟩
        rw [spot]
        cases dir <;> simp only [sign,Bool.false_eq_true,ite_true,ite_false] at edge ⊢ <;> omega)
      ((ht.trans reach).trans (add_le_add_left wg _)) hg.ge
    rw [next] at got
    obtain ⟨y,yz,late,last⟩ := ih (by omega) z (zh.trans ht) got (by
      refine le_of_add_le_add_right (a:=3205700*j.s.high) ?_
      calc b+(m:Time)*(3205700*j.s.high)+3205700*j.s.high = b+((m+1:ℕ):Time)*(3205700*j.s.high) := by push_cast; ring
        _ ≤ t+100000000000*j.s.high := lo
        _ = g+100000000000*j.s.high+3205700*j.s.high := by rw [hg]; ring
        _ ≤ z+100000000000*j.s.high+3205700*j.s.high := by gcongr)
    exact ⟨y,yz.trans zh,late,last⟩

/-- Before the strike no member of a colony stands beside our end if the end is 22 or more pitches short of its centre. -/
theorem Urgent.past_inner (q : e.Urgent k v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) {c : Bool} {O : ℤ} {n m : ℕ} (diff : e.y ≠ O) (on : n < j.s.Q)
    (near : |Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)-Nineteen.place j.s O n| < (j.s.B:ℤ))
    (edge : if c then (n:ℤ)+22 ≤ center j.s else center j.s+22 ≤ (n:ℤ)) (small : m ≤ 224)
    (mem : belonging j.A O (O+((n:ℤ)-(m:ℤ)*sign c)*j.s.B) t)
    (lo : b ≤ t+99000000000*j.s.high) (safe : t+3*j.s.high ≤ e.u ∨ t+20*j.s.high ≤ v) : False := by
  have size := q.core.size
  have tb : t ≤ b := by
    rcases safe with early|early
    · exact (le_self_add.trans early).trans q.land.starts
    exact le_of_add_le_add_right (early.trans q.land.room)
  have hi : t ≤ v+60000000*j.s.high := tb.trans (q.land.drySide.le.trans le_self_add)
  have scale : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have wide : (4000:ℤ)*j.s.B ≤ (j.s.next.B:ℤ) := by
    rw [(limits j.s).1]
    exact_mod_cast Nat.mul_le_mul_right j.s.B (show 4000 ≤ j.s.Q by omega)
  obtain ⟨w,u,eq,warm,past,wait,prior⟩ := q.near_absent f init big diff near
  have oni : (if c then 0 else j.s.Q-1) < j.s.Q := by split <;> omega
  have stop : b ≤ e.v := q.land.drySide.le.trans (le_self_add.trans q.room.le)
  have zb : w+299999999997*j.s.high+3*j.s.high = b := by rw [eq]; ring
  have lt : w+299999999997*j.s.high ≤ b := le_self_add.trans zb.le
  have cap : t ≤ w+reachSpan j.s := by
    refine hi.trans ((add_le_add_left q.land.room _).trans ?_)
    rw [eq]
    unfold Locus.reachSpan
    rw [show w+300000000000*j.s.high+20*j.s.high+60000000*j.s.high = w+300060000020*j.s.high by ring]
    refine add_le_add_right (mul_le_mul_of_nonneg_right ?_ zero_le) _
    exact_mod_cast (show 300060000020 ≤ 10000000*j.s.Q by omega)
  obtain ⟨z,zt,late,last⟩ := near_walk_short f (dir:=c) (T:=t) on eq warm past wait prior cap
    (by
      intro y dist
      refine near_quiet f size q.first q.hit eq.symm q.land.starts oni ?_ (lt.trans stop) ?_
      · have := abs_sub_le y (Nineteen.place j.s O n) (Nineteen.place j.s e.y (if c then 0 else j.s.Q-1))
        rw [abs_sub_comm (Nineteen.place j.s O n)] at this
        omega
      rcases q.land.choice with same|gone
      · exact .inl (zb.le.trans same.le)
      exact .inr (.inl ((add_le_add_left lt _).trans gone.le)))
    (by
      intro l hl
      have bound : (l:ℤ)*j.s.B ≤ 224*j.s.B := mul_le_mul_of_nonneg_right (by omega) scale.le
      have zero : 0 ≤ (l:ℤ)*j.s.B := mul_nonneg (by simp) scale.le
      have line : O+((n:ℤ)-(l:ℤ)*sign c)*j.s.B = Nineteen.place j.s O n-(l:ℤ)*j.s.B*sign c := by
        unfold Nineteen.place; ring
      rw [line]
      refine near_quiet f size q.first q.hit eq.symm q.land.starts oni ?_ (hi.trans q.room.le) ?_
      · rw [abs_lt] at near
        have : |Nineteen.place j.s O n-(l:ℤ)*j.s.B*sign c-Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)| ≤
            225*j.s.B := by
          rw [abs_le]
          cases c <;> simp only [sign,Bool.false_eq_true,ite_true,ite_false] at near ⊢ <;> omega
        omega
      exact safe.imp_right .inl)
    edge size m small t le_rfl mem (by
      refine le_trans ?_ (add_le_add_right (show 99000000000*j.s.high+(m:Time)*(3205700*j.s.high) ≤
        100000000000*j.s.high from ?_) t)
      · rw [←add_assoc]
        exact add_le_add_left lo _
      rw [←mul_assoc,←add_mul]
      refine mul_le_mul_of_nonneg_right ?_ zero_le
      exact_mod_cast (show 99000000000+m*3205700 ≤ 100000000000 by omega))
  exact q.end_apart f diff on near late (zt.trans tb) last

/-- The same if that end is 200 or more pitches past its centre. -/
theorem Urgent.past_outer (q : e.Urgent k v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) {c : Bool} {O : ℤ} {n m : ℕ} (diff : e.y ≠ O) (on : n < j.s.Q)
    (near : |Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)-Nineteen.place j.s O n| < (j.s.B:ℤ))
    (far : if c then center j.s+200 ≤ (n:ℤ) else (n:ℤ)+200 ≤ center j.s) (small : m ≤ 32)
    (mem : belonging j.A O (O+((n:ℤ)-(m:ℤ)*sign c)*j.s.B) t) (lo : b ≤ t+100000000000*j.s.high)
    (safe : t+3*j.s.high ≤ e.u ∨ t+20*j.s.high ≤ v) : False := by
  have tb : t ≤ b := by
    rcases safe with early|early
    · exact (le_self_add.trans early).trans q.land.starts
    exact le_of_add_le_add_right (early.trans q.land.room)
  have ray (l : ℕ) : (Locus.ray j.s (Nineteen.place j.s O n) (!c)).place l = O+((n:ℤ)-(l:ℤ)*sign c)*j.s.B := by
    cases c <;> simp only [Locus.ray,Nineteen.place,sign,Bool.not_true,Bool.not_false,Bool.false_eq_true,
      ite_true,ite_false] <;> ring
  refine q.near_exclude f init big (c:=c) (c':=!c) (O:=O) (n:=n) (M:=0) (r:=m) (t:=t) diff on near (by decide) small
    ?_ (by simpa only [mul_zero,zero_add,ray] using mem) lo (tb.trans (q.land.drySide.le.trans le_self_add))
    (safe.imp_right .inl)
  intro l hl
  obtain rfl : l = 0 := by omega
  refine ⟨n,by simp [Locus.ray,Nineteen.place],⟨by simp,by exact_mod_cast on⟩,?_⟩
  cases c <;> simpa using far

/-- The same after the strike, from the second pitch on that no hit disturbs. A member there would need members at that
pitch for most of the ten billion dwells before. -/
theorem Urgent.outer_early (q : e.Urgent k v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) {c : Bool} {O : ℤ} {n m : ℕ} (diff : e.y ≠ O) (on : n < j.s.Q)
    (near : |Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)-Nineteen.place j.s O n| < (j.s.B:ℤ))
    (small : m ≤ 32) (far : if c then center j.s+m+200 ≤ (n:ℤ) else (n:ℤ)+m+200 ≤ center j.s)
    (mem : belonging j.A O (O+((n:ℤ)-(m:ℤ)*sign c)*j.s.B) t)
    (lo : b ≤ t+10*j.s.high) (hi : t ≤ v+60000000*j.s.high)
    (safe : ∀ z s, hitAt j.s j.L j.h e.y e.a false z s →
      6*(j.s.B:ℤ) < (z-(O+((n:ℤ)-(m:ℤ)*sign c)*j.s.B))*sign c) : False := by
  have size := q.core.size
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have scale : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have center₀ : center j.s = (j.s.Q:ℤ)/2 := rfl
  obtain ⟨w,u,eq,warm,past,wait,prior⟩ := q.near_absent f init big diff near
  have reach := q.near_lee_dates eq hi
  have ext (l : ℕ) (hl : m ≤ l) : ∀ z s, hitAt j.s j.L j.h e.y e.a false z s →
      6*(j.s.B:ℤ) < (z-(O+((n:ℤ)-(l:ℤ)*sign c)*j.s.B))*sign c := by
    intro z s h
    have away := safe z s h
    have more : (m:ℤ)*j.s.B ≤ (l:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by exact_mod_cast hl) scale.le
    rw [show O+((n:ℤ)-(m:ℤ)*sign c)*(j.s.B:ℤ) = O+(n:ℤ)*j.s.B-(m:ℤ)*j.s.B*sign c by ring] at away
    rw [show O+((n:ℤ)-(l:ℤ)*sign c)*(j.s.B:ℤ) = O+(n:ℤ)*j.s.B-(l:ℤ)*j.s.B*sign c by ring]
    cases c <;> simp only [sign,Bool.false_eq_true,ite_true,ite_false] at away ⊢ <;> omega
  have ray (l : ℕ) : (Locus.ray j.s (O+((n:ℤ)-(m:ℤ)*sign c)*j.s.B) (!c)).place l =
      O+((n:ℤ)-((m+l:ℕ):ℤ)*sign c)*j.s.B := by
    cases c <;> simp only [Locus.ray,sign,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] <;>
      push_cast <;> ring
  have inside : 0 ≤ (n:ℤ)-(m:ℤ)*sign c ∧ (n:ℤ)-(m:ℤ)*sign c < (j.s.Q:ℤ) := by
    cases c <;> simp only [sign,Bool.false_eq_true,ite_true,ite_false] at far ⊢ <;> omega
  have side : if (!c) then (n:ℤ)-(m:ℤ)*sign c+200 ≤ center j.s else center j.s+200 ≤ (n:ℤ)-(m:ℤ)*sign c := by
    cases c <;> simp only [sign,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at far ⊢ <;> omega
  have slices : Slices j.A O (O+((n:ℤ)-(m:ℤ)*sign c)*j.s.B) (!c) (w+5000000000*j.s.high) t := by
    intro g h first step done short
    have calm (l : ℕ) (hl : l ≤ 120) : Quiet j.s j.L j.h (O+((n:ℤ)-((m+l:ℕ):ℤ)*sign c)*j.s.B) w t :=
      q.near_lee_quiet f near (by omega) eq hi (ext _ (by omega))
    have start : w ≤ g := le_self_add.trans first
    have ready := warm.trans start
    have seen (l : ℕ) (hl : l ≤ 120) := Quiet.inside (calm l hl) start done
    refine ⟨⟨(n:ℤ)-(m:ℤ)*sign c,rfl,inside,side⟩,step,short,?_,?_,?_⟩
    · intro l hl
      rw [ray]
      exact j.quiet_column (seen l hl) ready
    · intro l hl z hz
      rw [ray]
      exact j.quiet_see (seen l hl) ready hz.1 hz.2
    intro l hl z hz
    dsimp only
    rw [ray]
    refine j.quiet_old f ((calm l hl).inside le_rfl (hz.2.trans done)) warm ((hz.2.trans done).trans reach)
      (c:=w+299999999997*j.s.high) ?_ (q.near_lee_past f near eq) on ?_ past ?_ prior
    · unfold Locus.reachSpan
      refine add_le_add_right (mul_le_mul_of_nonneg_right ?_ zero_le) _
      exact_mod_cast (show 299999999997 ≤ 10000000*j.s.Q by omega)
    · unfold Nineteen.place
      rw [show O+((n:ℤ)-((m+l:ℕ):ℤ)*sign c)*(j.s.B:ℤ)-(O+(n:ℤ)*j.s.B) = -(((m+l:ℕ):ℤ)*sign c*j.s.B) by ring,abs_neg,
        abs_mul,abs_mul,show |sign c| = 1 by cases c <;> simp [sign],mul_one,Nat.abs_cast,Nat.abs_cast]
      exact mul_le_mul_of_nonneg_right (by omega) (by simp)
    refine wait.trans (le_min (first.trans (le_self_add.trans hz.1)) ?_)
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  obtain ⟨A,hA⟩ : ∃ A, A = w+295000000000*j.s.high := ⟨_,rfl⟩
  have Ab : A+5000000000*j.s.high = b := by rw [hA,eq]; ring
  have mid : A+4000000000*j.s.high+3*j.s.high ≤ b := by
    rw [←Ab,add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  obtain ⟨z,zl,zh,early⟩ := slices.start (j.slice_bound f) mem (a:=A)
    (by rw [hA]; exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
    (by
      refine le_of_add_le_add_right (a:=10*j.s.high) (le_trans ?_ lo)
      rw [←Ab,add_assoc,←add_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
    (by
      refine hi.trans ((add_le_add_left q.land.room _).trans ?_)
      rw [←Ab,add_assoc,add_assoc,←add_mul,←add_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  have zb : z+3*j.s.high ≤ b := (add_le_add_left zh _).trans mid
  refine q.past_outer f init big diff on near (by
    cases c <;> simp only [Bool.false_eq_true,ite_true,ite_false] at far ⊢ <;> omega) small early ?_ ?_
  · rw [←Ab]
    exact add_le_add zl.le (mul_le_mul_of_nonneg_right (by norm_num) zero_le)
  rcases q.land.choice with same|gone
  · exact .inl (zb.trans same.le)
  exact .inr ((add_le_add_left (le_self_add.trans zb) _).trans gone.le)
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.steady
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.past_inner
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.past_outer
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.outer_early
