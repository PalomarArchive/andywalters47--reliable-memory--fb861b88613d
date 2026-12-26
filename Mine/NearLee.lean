module

public import Mine.NearLeePen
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

/-! A colony that covers one of our end pitches with its centre on the far side of that end. Just outside the reach of the
strike it has neither a member nor a letter near Finish, during the whole window. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Seventeen.Locus Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {a b c t u v w : Time} {i k : ℕ} {x : ℤ}

/-- `near_walk` with the empty pitch up to 80 pitches from the goal. -/
theorem near_walk_by (f : funded j.s) {O : ℤ} {n k : ℕ} {dir : Bool} {T : Time} (on : k < j.s.Q)
    (beside : |(n:ℤ)-(k:ℤ)| ≤ 80)
    (eq : b = w+300000000000*j.s.high) (warm : 2*j.s.high ≤ w) (past : w+j.s.high < u)
    (wait : u+170000*j.s.high ≤ w+5000000000*j.s.high) (prior : ¬atIndex j.r j.h O k u)
    (reach : T ≤ w+reachSpan j.s)
    (pre : ∀ z, 25*|z-Nineteen.place j.s O k| ≤ (j.s.next.B:ℤ) → Quiet j.s j.L j.h z w (w+299999999997*j.s.high))
    (calm : ∀ l : ℕ, l ≤ 45 → Quiet j.s j.L j.h (O+((n:ℤ)-(l:ℤ)*sign dir)*j.s.B) w T)
    (edge : if dir then (n:ℤ)+200 ≤ center j.s else center j.s+200 ≤ (n:ℤ)) (size : 100000000000 ≤ j.s.Q) :
    ∀ m : ℕ, m ≤ 45 → ∀ t ≤ T, belonging j.A O (O+((n:ℤ)-(m:ℤ)*sign dir)*j.s.B) t →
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
    have seen (l : ℕ) (hl : l ≤ 45) (z : Time) (hz : z ≤ t) :
        Quiet j.s j.L j.h (O+((n:ℤ)-(l:ℤ)*sign dir)*j.s.B) w z := (calm l hl).inside le_rfl (hz.trans ht)
    have old (l : ℕ) (hl : l ≤ 45) : ∀ z ∈ Set.Icc (g+2*j.s.high) t,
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
        rw [show O+((n:ℤ)-(l:ℤ)*sign dir)*(j.s.B:ℤ)-(O+(k:ℤ)*j.s.B) = ((n:ℤ)-k-(l:ℤ)*sign dir)*j.s.B by ring,
          abs_mul,Nat.abs_cast]
        refine mul_le_mul_of_nonneg_right ?_ (by simp)
        rw [abs_le] at beside ⊢
        cases dir <;> simp only [sign,Bool.false_eq_true,ite_true,ite_false] <;> omega
      refine wait.trans (le_min (low.trans (le_self_add.trans hz.1)) ?_)
      exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
    have quiet (l : ℕ) (hl : l ≤ 45) := Quiet.inside (seen l hl t le_rfl) wg le_rfl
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

/-- The columns next to an end, seen from the empty date before the strike to the end of the window. -/
theorem Urgent.near_lee_quiet (q : e.Urgent k v a b) (f : funded j.s) {c : Bool} {O : ℤ} {n m : ℕ} {w : Time}
    (near : |Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)-Nineteen.place j.s O n| < (j.s.B:ℤ)) (small : m ≤ 300)
    (eq : b = w+300000000000*j.s.high) (hi : t ≤ v+60000000*j.s.high)
    (safe : ∀ z s, hitAt j.s j.L j.h e.y e.a false z s → 6*(j.s.B:ℤ) < (z-(O+((n:ℤ)-(m:ℤ)*sign c)*j.s.B))*sign c) :
    Quiet j.s j.L j.h (O+((n:ℤ)-(m:ℤ)*sign c)*j.s.B) w t := by
  have size := q.core.size
  have scale : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have wide : (5000:ℤ)*j.s.B ≤ (j.s.next.B:ℤ) := by
    rw [(limits j.s).1]
    exact_mod_cast Nat.mul_le_mul_right j.s.B (show 5000 ≤ j.s.Q by omega)
  have oni : (if c then 0 else j.s.Q-1) < j.s.Q := by split <;> omega
  have bound : (m:ℤ)*j.s.B ≤ 300*j.s.B := mul_le_mul_of_nonneg_right (by omega) scale.le
  have zero : 0 ≤ (m:ℤ)*j.s.B := mul_nonneg (by simp) scale.le
  have line : O+((n:ℤ)-(m:ℤ)*sign c)*j.s.B = Nineteen.place j.s O n-(m:ℤ)*j.s.B*sign c := by
    unfold Nineteen.place; ring
  rw [line] at safe ⊢
  refine near_quiet f size q.first q.hit eq.symm q.land.starts oni ?_ (hi.trans q.room.le) (.inr (.inr fun z s h => ?_))
  · rw [abs_lt] at near
    have : |Nineteen.place j.s O n-(m:ℤ)*j.s.B*sign c-Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)| ≤
        301*j.s.B := by
      rw [abs_le]
      cases c <;> simp only [sign,Bool.false_eq_true,ite_true,ite_false] at near ⊢ <;> omega
    omega
  have away := safe z s h
  rw [lt_abs]
  cases c <;> simp only [sign,Bool.false_eq_true,ite_true,ite_false] at away ⊢ <;> omega

/-- The dates of the window lie within the reach of a history that starts before the strike. -/
theorem Urgent.near_lee_dates (q : e.Urgent k v a b) {w : Time} (eq : b = w+300000000000*j.s.high)
    (hi : t ≤ v+60000000*j.s.high) : t ≤ w+reachSpan j.s := by
  have size := q.core.size
  refine hi.trans ((add_le_add_left q.land.room _).trans ?_)
  rw [eq]
  unfold Locus.reachSpan
  rw [show w+300000000000*j.s.high+20*j.s.high+60000000*j.s.high = w+300060000020*j.s.high by ring]
  refine add_le_add_right (mul_le_mul_of_nonneg_right ?_ zero_le) _
  exact_mod_cast (show 300060000020 ≤ 10000000*j.s.Q by omega)

/-- Before the strike every column near a conflicting pitch is quiet. -/
theorem Urgent.near_lee_past (q : e.Urgent k v a b) (f : funded j.s) {c : Bool} {O : ℤ} {n : ℕ} {w : Time}
    (near : |Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)-Nineteen.place j.s O n| < (j.s.B:ℤ))
    (eq : b = w+300000000000*j.s.high) :
    ∀ z, 25*|z-Nineteen.place j.s O n| ≤ (j.s.next.B:ℤ) → Quiet j.s j.L j.h z w (w+299999999997*j.s.high) := by
  intro y dist
  have size := q.core.size
  have scale : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have wide : (4000:ℤ)*j.s.B ≤ (j.s.next.B:ℤ) := by
    rw [(limits j.s).1]
    exact_mod_cast Nat.mul_le_mul_right j.s.B (show 4000 ≤ j.s.Q by omega)
  have oni : (if c then 0 else j.s.Q-1) < j.s.Q := by split <;> omega
  have stop : b ≤ e.v := q.land.drySide.le.trans (le_self_add.trans q.room.le)
  have zb : w+299999999997*j.s.high+3*j.s.high = b := by rw [eq]; ring
  have lt : w+299999999997*j.s.high ≤ b := le_self_add.trans zb.le
  refine near_quiet f size q.first q.hit eq.symm q.land.starts oni ?_ (lt.trans stop) ?_
  · have := abs_sub_le y (Nineteen.place j.s O n) (Nineteen.place j.s e.y (if c then 0 else j.s.Q-1))
    rw [abs_sub_comm (Nineteen.place j.s O n)] at this
    omega
  rcases q.land.choice with same|gone
  · exact .inl (zb.le.trans same.le)
  exact .inr (.inl ((add_le_add_left lt _).trans gone.le))

/-- No letter near Finish of such a colony stands outside the reach of the strike. -/
theorem Urgent.near_lee_old (q : e.Urgent k v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) {c : Bool} {O : ℤ} {n m : ℕ} (diff : e.y ≠ O) (on : n < j.s.Q)
    (near : |Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)-Nineteen.place j.s O n| < (j.s.B:ℤ))
    (small : m ≤ 300) (lo : b ≤ t) (hi : t ≤ v+60000000*j.s.high)
    (safe : ∀ z s, hitAt j.s j.L j.h e.y e.a false z s → 6*(j.s.B:ℤ) < (z-(O+((n:ℤ)-(m:ℤ)*sign c)*j.s.B))*sign c)
    (host : hosted j.A O (O+((n:ℤ)-(m:ℤ)*sign c)*j.s.B) t) (off : ¬member j.A (O+((n:ℤ)-(m:ℤ)*sign c)*j.s.B) t) :
    ¬Seventeen.durable (atCell j.A ⟨O+((n:ℤ)-(m:ℤ)*sign c)*j.s.B,t⟩) (15000000*j.s.Q) := by
  intro old
  have size := q.core.size
  obtain ⟨w,u,eq,warm,past,wait,prior⟩ := q.near_absent f init big diff near
  have calm := q.near_lee_quiet f near small eq hi safe
  refine j.quiet_old f calm warm (q.near_lee_dates eq hi) (c:=w+299999999997*j.s.high) ?_
    (q.near_lee_past f near eq) on ?_ past ?_ prior host.2 ⟨host.1,off,old.resolve_left off⟩
  · unfold Locus.reachSpan
    refine add_le_add_right (mul_le_mul_of_nonneg_right ?_ zero_le) _
    exact_mod_cast (show 299999999997 ≤ 10000000*j.s.Q by omega)
  · unfold Nineteen.place
    rw [show O+((n:ℤ)-(m:ℤ)*sign c)*(j.s.B:ℤ)-(O+(n:ℤ)*j.s.B) = -((m:ℤ)*sign c*j.s.B) by ring,abs_neg,
      abs_mul,abs_mul,show |sign c| = 1 by cases c <;> simp [sign],mul_one,Nat.abs_cast,Nat.abs_cast]
    exact mul_le_mul_of_nonneg_right (by omega) (by simp)
  refine wait.trans (le_min ?_ (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _))
  refine le_trans ?_ (eq.symm.le.trans lo)
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _

/-- No member of such a colony stands outside the reach of the strike: it would have had an inner neighbour, and so on
to a place 45 pitches further out, where none can be. -/
theorem Urgent.near_lee_none (q : e.Urgent k v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) {c : Bool} {O : ℤ} {n m : ℕ} (diff : e.y ≠ O) (on : n < j.s.Q)
    (near : |Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)-Nineteen.place j.s O n| < (j.s.B:ℤ))
    (small : m ≤ 35) (far : if c then center j.s+300 ≤ (n:ℤ) else (n:ℤ)+300 ≤ center j.s)
    (mem : belonging j.A O (O+((n:ℤ)-(m:ℤ)*sign c)*j.s.B) t)
    (lo : b ≤ t) (hi : t ≤ v+60000000*j.s.high)
    (safe : ∀ z s, hitAt j.s j.L j.h e.y e.a false z s →
      6*(j.s.B:ℤ) < (z-(O+((n:ℤ)-(m:ℤ)*sign c)*j.s.B))*sign c) : False := by
  have size := q.core.size
  have scale : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have center₀ : center j.s = (j.s.Q:ℤ)/2 := rfl
  obtain ⟨w,u,eq,warm,past,wait,prior⟩ := q.near_absent f init big diff near
  obtain ⟨N,hN⟩ : ∃ N : ℕ, (N:ℤ) = (n:ℤ)-((m+45:ℕ):ℤ)*sign c := by
    refine ⟨((n:ℤ)-((m+45:ℕ):ℤ)*sign c).toNat,Int.toNat_of_nonneg ?_⟩
    cases c <;> simp only [sign,Bool.false_eq_true,ite_true,ite_false] at far ⊢ <;> omega
  have back (l : ℕ) (h : l ≤ 45) : (N:ℤ)-(l:ℤ)*sign (!c) = (n:ℤ)-((m+45-l:ℕ):ℤ)*sign c := by
    rw [hN]
    cases c <;> simp only [sign,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] <;> omega
  have ext (l : ℕ) (hl : m ≤ l) : ∀ z s, hitAt j.s j.L j.h e.y e.a false z s →
      6*(j.s.B:ℤ) < (z-(O+((n:ℤ)-(l:ℤ)*sign c)*j.s.B))*sign c := by
    intro z s h
    have away := safe z s h
    have more : (m:ℤ)*j.s.B ≤ (l:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by exact_mod_cast hl) scale.le
    rw [show O+((n:ℤ)-(m:ℤ)*sign c)*(j.s.B:ℤ) = O+(n:ℤ)*j.s.B-(m:ℤ)*j.s.B*sign c by ring] at away
    rw [show O+((n:ℤ)-(l:ℤ)*sign c)*(j.s.B:ℤ) = O+(n:ℤ)*j.s.B-(l:ℤ)*j.s.B*sign c by ring]
    cases c <;> simp only [sign,Bool.false_eq_true,ite_true,ite_false] at away ⊢ <;> omega
  have line (l : ℕ) (h : l ≤ 45) : O+((N:ℤ)-(l:ℤ)*sign (!c))*(j.s.B:ℤ) = O+((n:ℤ)-((m+45-l:ℕ):ℤ)*sign c)*j.s.B := by
    rw [back l h]
  obtain ⟨z,zt,late,last⟩ := near_walk_by f (n:=N) (k:=n) (dir:=!c) (T:=t) on
    (by
      rw [hN,abs_le]
      cases c <;> simp only [sign,Bool.false_eq_true,ite_true,ite_false] <;> omega)
    eq warm past wait prior (q.near_lee_dates eq hi) (q.near_lee_past f near eq)
    (fun l hl => by
      rw [line l hl]
      exact q.near_lee_quiet f near (by omega) eq hi (ext _ (by omega)))
    (by
      rw [hN]
      cases c <;> simp only [sign,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at far ⊢ <;> omega)
    size 45 le_rfl t le_rfl (by
      rw [line 45 le_rfl,show m+45-45 = m by omega]
      exact mem) (by
      refine add_le_add lo ?_
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) zero_le)
  have ray (l : ℕ) : (Locus.ray j.s (Nineteen.place j.s O n) (!c)).place l = O+((n:ℤ)-(l:ℤ)*sign c)*j.s.B := by
    cases c <;> simp only [Locus.ray,Nineteen.place,sign,Bool.not_true,Bool.not_false,Bool.false_eq_true,
      ite_true,ite_false] <;> ring
  have cut : 32*((m+45)/32)+(m+45)%32 = m+45 := Nat.div_add_mod _ 32
  refine q.near_exclude f init big (c:=c) (c':=!c) (O:=O) (n:=n) (M:=(m+45)/32) (r:=(m+45)%32) (t:=z) diff on near
    (by omega) (by omega) ?_ ?_ late (zt.trans hi) (.inr (.inr fun l hl y s h => ?_))
  · intro l hl
    refine ⟨(n:ℤ)-((32*l:ℕ):ℤ)*sign c,ray _,?_,?_⟩
    · unfold innerAddr
      have := on
      cases c <;> simp only [sign,Bool.false_eq_true,ite_true,ite_false] at far ⊢ <;> omega
    cases c <;> simp only [sign,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at far ⊢ <;>
      omega
  · rw [cut,ray,←hN]
    exact last
  have away := ext (32*((m+45)/32)+l) (by omega) y s h
  rw [ray,lt_abs]
  cases c <;> simp only [sign,Bool.false_eq_true,ite_true,ite_false] at away ⊢ <;> omega
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
