module

public import Mine.NearLane
public import Gacs.Paper.Gap15.TwoInspections
public import Gacs.Paper.Gap15.EarlyStamp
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
public import Finish.Opening

/-! No member of another colony that covers one of our two end pitches can stand next to that end when a strike
lands. Only one full row at one date is used (a row of the two dwells of `settled` has it), and the damage-free
past that every recovery window has. The long settled wait is not used. The one range left open is a colony whose
member there is within 200 pitches of its own centre or on its far side. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
variable {s : Level} {S D : Type} {A : Scene s S D} {o y : ℤ} {r : Bool} {a b u : Time} {k : ℕ}

/-- `from_inward` for any distance up to 32. -/
theorem Slices.near_inward (h : Slices A o y r u b) (p : sliceBound A) (small : k ≤ 32)
    (seen : belonging A o ((ray s y r).place k) b) (d : u ≤ a)
    (room : a+11000000000*s.high ≤ b) :
    ∃ t, a < t ∧ t ≤ b ∧ belonging A o y t := by
  let c := b - 11000000000*s.high
  have l : a ≤ c := le_tsub_of_add_le_right room
  have e : c+11000000000*s.high = b := tsub_add_cancel_of_le (le_add_self.trans room)
  have charge := p (h (d.trans l) (tsub_le_self : c ≤ b) le_rfl e.ge) small seen
  have cheap : tariff k < 11000000000 := by unfold tariff; split <;> norm_num
  obtain ⟨t,f,g,z⟩ := member_date (i:=11000000000) charge cheap (by simpa using e.le)
  exact ⟨t,l.trans_lt f,g.trans e.le,z⟩
end
end Gacs.Paper.Seventeen.Locus

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section
namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d) {o o' : ℤ} {dir dir' : Bool} {a b c t u v w : Time}
  {i k M : ℕ} {x : ℤ}

/-- One member seen at b, up to 32 pitches behind the M-th block of a clean outer strip. Its row is not assumed. -/
structure NearSight (o : ℤ) (i : ℕ) (dir : Bool) (M : ℕ) (a c b : Time) : Prop where
  ready : 2*j.s.high ≤ a
  room : a+100000000000*j.s.high ≤ c
  span : c ≤ a+reachSpan j.s
  full : b ≤ a+reachSpan j.s
  late : a+112000000000*j.s.high ≤ b
  addr : i < j.s.Q
  small : M ≤ 6
  edge : ∀ m ≤ M, sector j.s o ((Locus.ray j.s (Nineteen.place j.s o i) dir).place (32*m)) dir
  pre : ∀ z, 25*|z-Nineteen.place j.s o i| ≤ (j.s.next.B:ℤ) → Quiet j.s j.L j.h z a c
  clear : ∀ k ≤ 120, Quiet j.s j.L j.h ((Locus.ray j.s (Nineteen.place j.s o i) dir).place (32*M+k)) a b
  seen : ∃ k ≤ 32, Gap15.belonging j.A o ((Locus.ray j.s (Nineteen.place j.s o i) dir).place (32*M+k)) b

variable {j}
theorem NearSight.inner (m : j.NearSight o i dir M a c b) {n : ℕ} (small : n ≤ 6) (k : ℕ) (within : k ≤ 120) :
    Quiet j.s j.L j.h ((Locus.ray j.s (Nineteen.place j.s o i) dir).place (32*n+k)) a c := by
  apply m.pre
  apply inspect (n:=32*n+k) (by have := reach_modulus j.s;omega)
  exact (ray_distance _ _ _ _).le

/-- `quiet_slices` without a row. -/
theorem NearSight.slices (m : j.NearSight o i dir M a c b) (f : Gap15.funded j.s)
    (past : a+j.s.high < u) (wait : u+170000*j.s.high ≤ c)
    (prior : ¬atIndex j.r j.h o i u) {n : ℕ} (small : n ≤ M) (last : v ≤ a+reachSpan j.s)
    (clear : ∀ k ≤ 120, Quiet j.s j.L j.h
      ((Locus.ray j.s (Nineteen.place j.s o i) dir).place (32*n+k)) a v) :
    Slices j.A o ((Locus.ray j.s (Nineteen.place j.s o i) dir).place (32*n))
      dir (u+170000*j.s.high) v := by
  intro l w first step done short
  have start : a ≤ l := le_self_add.trans
    (past.le.trans (le_self_add.trans first))
  have seen (k) (hk : k ≤ 120) := Quiet.inside (clear k hk) start done
  have ready := m.ready.trans start
  have n6 := small.trans m.small
  refine ⟨m.edge _ small,step,short,?_,?_,?_⟩
  · intro k hk
    rw [ray_add]
    exact j.quiet_column (seen k hk) ready
  · intro k hk t ht
    rw [ray_add]
    exact j.quiet_see (seen k hk) ready ht.1 ht.2
  intro k hk t ht
  dsimp only
  rw [ray_add]
  have tv := ht.2.trans done
  have age := first.trans (le_self_add.trans ht.1)
  have cost : ((32*n+k:ℕ):ℤ) ≤ 312 := by omega
  have w := mul_le_mul_of_nonneg_right cost (show (0:ℤ) ≤ j.s.B by simp)
  exact j.quiet_old f ((clear k hk).inside le_rfl tv) m.ready
    (tv.trans last) m.span m.pre m.addr
    ((ray_distance _ _ _ _).le.trans w) past (le_min age wait) prior

/-- `recover_at` for a single member. -/
theorem NearSight.recover (m : j.NearSight o i dir M a c b) (f : Gap15.funded j.s)
    (past : a+j.s.high < u) (wait : u+170000*j.s.high ≤ a+30000000000*j.s.high)
    (prior : ¬atIndex j.r j.h o i u) :
    ∃ v, a+30000000000*j.s.high ≤ v ∧ v ≤ c ∧
      Gap15.belonging j.A o (Nineteen.place j.s o i) v ∧
      Slices j.A o (Nineteen.place j.s o i) dir (u+170000*j.s.high) v := by
  have price : sliceBound j.A := j.slice_bound f
  have eq : a+96000000000*j.s.high+4000000000*j.s.high = a+100000000000*j.s.high := by ring
  have delay : a+30000000000*j.s.high+(M:Time)*(11000000000*j.s.high) ≤
      a+96000000000*j.s.high := by
    apply le_trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (show (M:Time) ≤ 6 by exact_mod_cast m.small) zero_le) _)
    exact le_of_eq (by ring)
  have early := le_self_add.trans delay
  have enough := (wait.trans early).trans (le_self_add.trans (eq.le.trans m.room))
  have path : Slices j.A o ((Locus.ray j.s (Nineteen.place j.s o i) dir).place (32*M)) dir
      (u+170000*j.s.high) b := m.slices f past enough prior le_rfl m.full m.clear
  obtain ⟨k,k32,mem₀⟩ := m.seen
  rw [←ray_add] at mem₀
  obtain ⟨t₁,l₁,h₁,mem₁⟩ := path.near_inward price k32 mem₀ (a:=a+101000000000*j.s.high)
    ((wait.trans early).trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _))
    ((show a+101000000000*j.s.high+11000000000*j.s.high = a+112000000000*j.s.high by ring).le.trans m.late)
  have far : a+96000000000*j.s.high+4000000000*j.s.high ≤ t₁ :=
    eq.le.trans ((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans l₁.le)
  obtain ⟨t,l,h,mem⟩ := Slices.earlier (Slices.prefix path h₁) price mem₁ (wait.trans early) far
  have tc := h.trans (eq.le.trans m.room)
  have pre (k : ℕ) (hk : k ≤ M) : Slices j.A o
      ((Locus.ray j.s (Nineteen.place j.s o i) dir).place (32*k)) dir (u+170000*j.s.high) c :=
    m.slices f past enough prior hk m.span (m.inner (hk.trans m.small))
  obtain ⟨w,wl,wt,hit⟩ := step_out price wait
    (fun k hk => Slices.prefix (pre k hk.le) tc) mem (delay.trans l.le)
  refine ⟨w,wl,wt.trans tc,hit,?_⟩
  intro v t e g u h
  simpa [Locus.ray] using pre 0 (Nat.zero_le _) e g (u.trans (wt.trans tc)) h

variable (j)
/-- What either witness yields once its pitch was empty at some early date. -/
def nearPresence (o : ℤ) (i : ℕ) (dir : Bool) (a : Time) : Prop :=
  ∀ u, a+j.s.high < u → u+170000*j.s.high ≤ a+30000000000*j.s.high → ¬atIndex j.r j.h o i u →
    ∃ v, a+30000000000*j.s.high ≤ v ∧ Gap15.belonging j.A o (Nineteen.place j.s o i) v ∧
      Slices j.A o (Nineteen.place j.s o i) dir (u+170000*j.s.high) v

theorem near_clash_from (f : Gap15.funded j.s) (one : j.nearPresence o i dir a) (two : j.nearPresence o' k dir' a)
    (on : i < j.s.Q) (diff : o ≠ o')
    (near : |Nineteen.place j.s o i-Nineteen.place j.s o' k| < (j.s.B:ℤ))
    (prior : ¬atIndex j.r j.h o i (a+2*j.s.high)) : False := by
  have hp := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have old : a+j.s.high < a+2*j.s.high := by rw [two_mul]; exact add_lt_add_right (lt_add_of_pos_right _ hp) _
  let anchor := a+2*j.s.high+170000*j.s.high
  let midway := a+5000000000*j.s.high
  have af : anchor+4000000000*j.s.high+170000*j.s.high ≤ midway := by
    unfold anchor midway
    rw [show a+2*j.s.high+170000*j.s.high+4000000000*j.s.high+170000*j.s.high =
      a+4000340002*j.s.high by ring]
    gcongr; norm_num
  have ac : anchor+4000000000*j.s.high ≤ midway := le_self_add.trans af
  have left : anchor ≤ midway := le_self_add.trans ac
  have rest : midway+11000000000*j.s.high ≤ a+30000000000*j.s.high := by
    unfold midway
    rw [show a+5000000000*j.s.high+11000000000*j.s.high = a+16000000000*j.s.high by ring]
    gcongr; norm_num
  have late := le_self_add.trans rest
  obtain ⟨w,wl,mw,sl⟩ := one _ old (left.trans late) prior
  obtain ⟨v,vl,vh,m⟩ := Slices.earlier sl (j.slice_bound f) mw (le_refl anchor)
    (ac.trans (late.trans wl))
  have no : ¬atIndex j.r j.h o' k v :=
    clash j.ok.1.1 diff near (present_member (c:=j.c) (M:=j.M) rfl m j.ground on)
  have wv := (add_le_add_left vh _).trans af
  obtain ⟨z,zl,mz,sr⟩ := two _ ((old.trans_le le_self_add).trans vl) (wv.trans late) no
  have ls : Slices j.A o (Nineteen.place j.s o i) dir midway w :=
    fun x => sl (left.trans x)
  have rs : Slices j.A o' (Nineteen.place j.s o' k) dir' midway z :=
    fun x => sr (wv.trans x)
  rcases le_total w z with wz|zw
  · exact j.no_pair (j.slice_bound f) ls rs mw mz diff near wz (rest.trans wl)
  rw [abs_sub_comm] at near
  exact j.no_pair (j.slice_bound f) rs ls mz mw diff.symm near zw (rest.trans zl)

/-- Two conflicting pitches of different colonies cannot both be witnessed. -/
theorem near_clash (f : Gap15.funded j.s) (one : j.nearPresence o i dir a) (two : j.nearPresence o' k dir' a)
    (on : i < j.s.Q) (on' : k < j.s.Q) (diff : o ≠ o')
    (near : |Nineteen.place j.s o i-Nineteen.place j.s o' k| < (j.s.B:ℤ)) : False := by
  by_cases miss : atIndex j.r j.h o i (a+2*j.s.high)
  · exact j.near_clash_from f two one on' diff.symm (by rwa [abs_sub_comm]) (clash j.ok.1.1 diff near miss)
  exact j.near_clash_from f one two on diff near miss

variable {j}
namespace RecoveryWindow
variable {e : j.RecoveryWindow}
open Gap15

theorem near_history (size : 100000000000 ≤ j.s.Q) :
    400000000000*j.s.high ≤ attribSpan j.s := by
  refine le_trans ?_ (show destruction j.s ≤ attribSpan j.s from le_self_add)
  unfold destruction
  refine mul_le_mul_of_nonneg_right ?_ zero_le
  have arm : 100 ≤ armCost := by decide
  have : 400000000000 ≤ 6*armCost*j.s.Q := by nlinarith
  exact_mod_cast this

/-- Damage in the last 300 billion dwells before w is damage of the window itself. -/
theorem near_seen (f : funded j.s) (size : 100000000000 ≤ j.s.Q)
    (eq : a+300000000000*j.s.high = w) (base : e.u ≤ w)
    (loc : x ∈ Ten.I j.s.next.B e.y false) (low : a < t+5*j.s.high) (high : t ≤ e.v+3*j.s.high)
    (bad : j.h x t ∈ j.L.L.bad) : hitAt j.s j.L j.h e.y e.a false x t := by
  refine ⟨loc,⟨e.past f t ?_,high.trans e.stop⟩,bad⟩
  calc e.u ≤ a+300000000000*j.s.high := base.trans eq.ge
    _ < t+5*j.s.high+300000000000*j.s.high := add_lt_add_left low _
    _ = t+300000000005*j.s.high := by ring
    _ ≤ t+400000000000*j.s.high := add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
    _ ≤ _ := add_le_add_right (near_history size) _

/-- A column near the row is quiet if its dates or its place avoid the strike. -/
theorem near_quiet (f : funded j.s) (size : 100000000000 ≤ j.s.Q)
    (first : e.Opening) (hit : e.impact v)
    (eq : a+300000000000*j.s.high = w) (base : e.u ≤ w) (on : i < j.s.Q)
    (loc : 100*|x-Nineteen.place j.s e.y i| ≤ 8*(j.s.next.B:ℤ)) (stop : b ≤ e.v)
    (safe : b+3*j.s.high ≤ e.u ∨ b+20*j.s.high ≤ v ∨
      ∀ z s, hitAt j.s j.L j.h e.y e.a false z s → 6*(j.s.B:ℤ) < |z-x|) :
    Quiet j.s j.L j.h x a b := by
  intro y side r low high bad
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have wide : (600:ℤ)*j.s.B ≤ (j.s.next.B:ℤ) := by
    rw [(limits j.s).1]
    exact_mod_cast Nat.mul_le_mul_right j.s.B (show 600 ≤ j.s.Q by omega)
  have inside : y ∈ Ten.I j.s.next.B e.y false := by
    apply test_interior on
    have := abs_sub_le y x (Nineteen.place j.s e.y i)
    omega
  have seen := near_seen f size eq base inside low (high.trans (add_le_add_left stop _)) bad
  have near := (e.close_by hit ⟨y,seen⟩).1
  rcases safe with early|after|far
  · have old : r ≤ e.u := high.trans early
    apply first.quiet y inside r (old.trans le_self_add) _ bad
    refine (hit.1.trans near).trans_le ?_
    rw [Fifteen.splitT,tau,←mul_assoc]
    have p : Fifteen.splitN Fifteen.paidIsland = 19668 := by decide
    rw [p,show p₂ = 2838 by rfl]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  · have bad := (after.trans_lt near).trans_le (add_le_add_left high _)
    rw [add_assoc,←add_mul] at bad
    exact bad.not_ge (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  exact (far y r seen).not_ge side

/-- Two damaged places of the window are less than fifteen pitches apart. -/
theorem near_hits {y z : ℤ} (one : hitAt j.s j.L j.h e.y e.a false y t)
    (two : hitAt j.s j.L j.h e.y e.a false z u) : |y-z| < 12*(j.s.B:ℤ) := by
  have l := Ten.in_I.mp one.1
  have r := Ten.in_I.mp two.1
  simp only [Bool.false_eq_true,ite_false] at l r
  have pos : (0:ℤ) < j.s.next.B := by exact_mod_cast (limits j.s.next).2.1
  have wide : |y-z| < 4*(j.s.next.B:ℤ) := by
    rw [abs_lt]
    omega
  exact (grouped j.r j.h e.guarded one two wide).1

/-- The row stamped at w did not come from the first 300 billion dwells of the history. -/
theorem near_started (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
    (size : 100000000000 ≤ j.s.Q) (row : cohort j.r j.h e.y w) (base : e.u ≤ w) (stop : w ≤ e.v) :
    300000000002*j.s.high < w := by
  by_contra! short
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have width : (j.s.next.B:ℤ) = (j.s.Q:ℤ)*j.s.B := by rw [(limits j.s).1,Nat.cast_mul]
  have half : j.s.Q/2 < j.s.Q := by omega
  have get {i : ℕ} (on : i < j.s.Q) : ∃ z t, 100*|z-Nineteen.place j.s e.y i| ≤ 9*(j.s.next.B:ℤ) ∧
      hitAt j.s j.L j.h e.y e.a false z t := by
    have wet : ¬deepPast j.s j.L j.h (Nineteen.place j.s e.y i) w :=
      fun dry => j.early_stamp init big row on dry short
    unfold deepPast at wet
    push Not at wet
    obtain ⟨z,near,t,hi,lo,bad⟩ := wet
    exact ⟨z,t,near,test_interior on near,⟨e.past f t (base.trans_lt lo),
      (hi.trans (add_le_add_left stop _)).trans e.stop⟩,bad⟩
  obtain ⟨y,_,ny,hy⟩ := get (show 0 < j.s.Q by omega)
  obtain ⟨z,_,nz,hz⟩ := get half
  have close := near_hits hy hz
  have far : 49*(j.s.next.B:ℤ) ≤ 100*(((j.s.Q/2:ℕ):ℤ)*j.s.B) := by
    rw [width]
    have : 49*(j.s.Q:ℤ) ≤ 100*((j.s.Q/2:ℕ):ℤ) := by omega
    nlinarith
  have tiny : 1500*(j.s.B:ℤ) ≤ (j.s.next.B:ℤ) := by
    rw [width]
    exact mul_le_mul_of_nonneg_right (by omega) pos.le
  unfold Nineteen.place at ny nz
  rw [abs_eq_max_neg] at ny nz close
  simp only [Nat.cast_zero,zero_mul,add_zero] at ny
  omega

/-- Either end pitch of our row, on the outward side of its own colony. -/
theorem near_outer (size : 100000000000 ≤ j.s.Q) (y : ℤ) (c : Bool) :
    Outer j.s y (Nineteen.place j.s y (if c then 0 else j.s.Q-1)) c := by
  intro m small
  cases c
  · refine ⟨(j.s.Q:ℤ)-1-m,?_,?_,?_⟩
    · simp only [Locus.ray,Nineteen.place,sign,Bool.false_eq_true,ite_false]
      rw [Nat.cast_sub (by omega : 1 ≤ j.s.Q)]
      push_cast
      ring
    · unfold innerAddr; omega
    simp only [Bool.false_eq_true,ite_false,center]; omega
  refine ⟨m,?_,?_,?_⟩
  · simp only [Locus.ray,Nineteen.place,sign,ite_true]
    push_cast
    ring
  · unfold innerAddr; omega
  simp only [ite_true,center]; omega

/-- One full row at w is a witness for both of its end pitches, whatever the strike does. -/
theorem near_own (f : funded j.s) (size : 100000000000 ≤ j.s.Q)
    (first : e.Opening) (hit : e.impact v)
    (eq : a+300000000000*j.s.high = w) (warm : 2*j.s.high ≤ a) (base : e.u ≤ w) (stop : w ≤ e.v)
    (when₀ : w = e.u ∨ w+20*j.s.high ≤ v) (row : cohort j.r j.h e.y w) (c : Bool) :
    j.nearPresence e.y (if c then 0 else j.s.Q-1) c a := by
  let i := if c then 0 else j.s.Q-1
  have on : i < j.s.Q := by unfold i; split <;> omega
  have wide : (4000:ℤ)*j.s.B ≤ (j.s.next.B:ℤ) := by
    rw [(limits j.s).1]
    exact_mod_cast Nat.mul_le_mul_right j.s.B (show 4000 ≤ j.s.Q by omega)
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  let z := a+299999999997*j.s.high
  have zw : z+3*j.s.high = w := by rw [←eq]; unfold z; ring
  have lt : z ≤ w := le_self_add.trans zw.le
  have reach : w ≤ a+reachSpan j.s := by
    rw [←eq]
    unfold Locus.reachSpan
    refine add_le_add_right (mul_le_mul_of_nonneg_right ?_ zero_le) _
    exact_mod_cast (show 300000000000 ≤ 10000000*j.s.Q by omega)
  have pre (y : ℤ) (dist : 25*|y-Nineteen.place j.s e.y i| ≤ (j.s.next.B:ℤ)) : Quiet j.s j.L j.h y a z := by
    refine near_quiet f size first hit eq base on (by omega) (lt.trans stop) ?_
    rcases when₀ with same|gone
    · exact .inl (zw.le.trans same.le)
    exact .inr (.inl ((add_le_add_left lt _).trans gone))
  have path : ∃ n ≤ 6, ∀ k ≤ 120, Quiet j.s j.L j.h
      ((Locus.ray j.s (Nineteen.place j.s e.y i) c).place (32*n+k)) a w := by
    have use (n : ℕ) (n6 : n ≤ 6) (no : ¬∃ k ≤ 120, ∃ z s, hitAt j.s j.L j.h e.y e.a false z s ∧
        |z-(Locus.ray j.s (Nineteen.place j.s e.y i) c).place (32*n+k)| ≤ 6*(j.s.B:ℤ)) :
        ∃ n ≤ 6, ∀ k ≤ 120, Quiet j.s j.L j.h
          ((Locus.ray j.s (Nineteen.place j.s e.y i) c).place (32*n+k)) a w := by
      push Not at no
      refine ⟨n,n6,fun k small => near_quiet f size first hit eq base on ?_ stop
        (.inr (.inr fun z s h => no k small z s h))⟩
      rw [ray_distance]
      have : ((32*n+k:ℕ):ℤ)*j.s.B ≤ 312*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
      omega
    by_cases bad : ∃ k ≤ 120, ∃ z s, hitAt j.s j.L j.h e.y e.a false z s ∧
        |z-(Locus.ray j.s (Nineteen.place j.s e.y i) c).place (32*0+k)| ≤ 6*(j.s.B:ℤ)
    swap
    · exact use 0 (by decide) bad
    apply use 5 (by decide)
    rintro ⟨m,m₀,y,_,hy,ny⟩
    obtain ⟨k,k₀,z,_,hz,nz⟩ := bad
    have close := near_hits hy hz
    have gap : 40*(j.s.B:ℤ) ≤ ((32*5+m:ℕ):ℤ)*j.s.B-((32*0+k:ℕ):ℤ)*j.s.B := by
      rw [←sub_mul]
      exact mul_le_mul_of_nonneg_right (by omega) pos.le
    rw [abs_eq_max_neg] at ny nz close
    cases c <;> simp only [Locus.ray,sign,Bool.false_eq_true,ite_true,ite_false,mul_one,mul_neg,neg_mul] at ny nz <;>
      omega
  have band : InspectionBand j.r j.h e.y i c a z w :=
    ⟨warm,add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _,lt,reach,on,row,
      near_outer size e.y c,pre,path⟩
  intro u past wait prior
  obtain ⟨v,l,_,m,q⟩ := j.recover_at f band past wait prior
  exact ⟨v,l,m,q⟩

/-- One foreign member within 224 pitches behind a pitch that conflicts with one of our ends. -/
theorem Urgent.near_exclude (q : e.Urgent k v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) {c c' : Bool} {O : ℤ} {n M r : ℕ} (diff : e.y ≠ O) (on : n < j.s.Q)
    (near : |Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)-Nineteen.place j.s O n| < (j.s.B:ℤ))
    (M6 : M ≤ 6) (r32 : r ≤ 32)
    (edge : ∀ m ≤ M, sector j.s O ((Locus.ray j.s (Nineteen.place j.s O n) c').place (32*m)) c')
    (mem : belonging j.A O ((Locus.ray j.s (Nineteen.place j.s O n) c').place (32*M+r)) t)
    (lo : b ≤ t+100000000000*j.s.high) (hi : t ≤ v+60000000*j.s.high)
    (safe : t+3*j.s.high ≤ e.u ∨ t+20*j.s.high ≤ v ∨
      ∀ k ≤ 120, ∀ z s, hitAt j.s j.L j.h e.y e.a false z s →
        6*(j.s.B:ℤ) < |z-(Locus.ray j.s (Nineteen.place j.s O n) c').place (32*M+k)|) : False := by
  have size := q.core.size
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have wide : (4000:ℤ)*j.s.B ≤ (j.s.next.B:ℤ) := by
    rw [(limits j.s).1]
    exact_mod_cast Nat.mul_le_mul_right j.s.B (show 4000 ≤ j.s.Q by omega)
  have scale : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have row : cohort j.r j.h e.y b := (q.land.base b ⟨le_self_add.trans q.land.near.le,le_rfl⟩).1.cohort
  have stop : b ≤ e.v := q.land.drySide.le.trans (le_self_add.trans q.room.le)
  have later := near_started f init big size row q.land.starts stop
  obtain ⟨w,eq⟩ := exists_add_of_le ((mul_le_mul_of_nonneg_right
    (by norm_num : (300000000000:Time) ≤ 300000000002) zero_le).trans later.le)
  rw [add_comm] at eq
  have warm : 2*j.s.high ≤ w := by
    have h := later.le.trans eq.le
    rw [show 300000000002*j.s.high = 2*j.s.high+300000000000*j.s.high by ring] at h
    exact le_of_add_le_add_right h
  have when₀ : b = e.u ∨ b+20*j.s.high ≤ v := q.land.choice.imp_right le_of_eq
  let i := if c then 0 else j.s.Q-1
  have oni : i < j.s.Q := by unfold i; split <;> omega
  have near' : |Nineteen.place j.s O n-Nineteen.place j.s e.y i| < (j.s.B:ℤ) := by rwa [abs_sub_comm]
  have one := near_own f size q.first q.hit eq.symm warm q.land.starts stop when₀ row c
  let z := w+299999999997*j.s.high
  have zb : z+3*j.s.high = b := by rw [eq]; unfold z; ring
  have lt : z ≤ b := le_self_add.trans zb.le
  have cap (T : Time) (h : T ≤ v+60000000*j.s.high) : T ≤ w+reachSpan j.s := by
    refine h.trans ((add_le_add_left q.land.room _).trans ?_)
    rw [eq]
    unfold Locus.reachSpan
    rw [show w+300000000000*j.s.high+20*j.s.high+60000000*j.s.high = w+300060000020*j.s.high by ring]
    refine add_le_add_right (mul_le_mul_of_nonneg_right ?_ zero_le) _
    exact_mod_cast (show 300060000020 ≤ 10000000*j.s.Q by omega)
  have two : j.NearSight O n c' M w z t := by
    refine ⟨warm,add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _,
      cap z (lt.trans (q.land.drySide.le.trans le_self_add)),cap t hi,?_,on,M6,edge,?_,?_,⟨r,r32,mem⟩⟩
    · have h := eq.symm.le.trans lo
      rw [show w+300000000000*j.s.high = w+200000000000*j.s.high+100000000000*j.s.high by ring] at h
      exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans
        (le_of_add_le_add_right h)
    · intro y dist
      refine near_quiet f size q.first q.hit eq.symm q.land.starts oni ?_ (lt.trans stop) ?_
      · have := abs_sub_le y (Nineteen.place j.s O n) (Nineteen.place j.s e.y i)
        omega
      rcases when₀ with same|gone
      · exact .inl (zb.le.trans same.le)
      exact .inr (.inl ((add_le_add_left lt _).trans gone))
    intro k small
    refine near_quiet f size q.first q.hit eq.symm q.land.starts oni ?_ (hi.trans q.room.le) ?_
    · have := abs_sub_le ((Locus.ray j.s (Nineteen.place j.s O n) c').place (32*M+k))
        (Nineteen.place j.s O n) (Nineteen.place j.s e.y i)
      rw [ray_distance] at this
      have : ((32*M+k:ℕ):ℤ)*j.s.B ≤ 312*j.s.B := mul_le_mul_of_nonneg_right (by omega) scale.le
      omega
    exact safe.imp_right (Or.imp_right fun h => h k small)
  refine j.near_clash f one (dir':=c') (k:=n) ?_ oni on diff near
  intro u past wait prior
  obtain ⟨v,l,_,m,s⟩ := two.recover f past wait prior
  exact ⟨v,l,m,s⟩

/-- Left end. A member at or left of our first pitch, of another colony that covers that pitch, whose address is at
least 200 past its own centre, cannot be there. The dates before the strike need nothing more, and the later ones
need the strike to be 39 pitches or more to its right. -/
theorem Urgent.near_no_foreign_left (q : e.Urgent k v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) {O : ℤ} (mem : belonging j.A O x t) (diff : e.y ≠ O)
    (side : x ≤ e.y) (close : e.y < x+224*(j.s.B:ℤ)) (covers : e.y < O+(j.s.Q:ℤ)*j.s.B)
    (outer : center j.s+200 ≤ addrAt j.A ⟨x,t⟩)
    (lo : b ≤ t+100000000000*j.s.high) (hi : t ≤ v+60000000*j.s.high)
    (safe : t+3*j.s.high ≤ e.u ∨ t+20*j.s.high ≤ v ∨
      ∀ z s, hitAt j.s j.L j.h e.y e.a false z s → x+39*(j.s.B:ℤ) ≤ z) : False := by
  have size := q.core.size
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  obtain ⟨g,hg⟩ : ∃ g, g = addrAt j.A ⟨x,t⟩ := ⟨_,rfl⟩
  have place : x = O+g*j.s.B := by rw [hg]; exact sub_eq_iff_eq_add.mp mem.1
  rw [←hg] at outer
  have center₀ : center j.s = (j.s.Q:ℤ)/2 := rfl
  let n := ((e.y-O)/j.s.B).toNat
  have low := Int.emod_nonneg (e.y-O) pos.ne'
  have high := Int.emod_lt_of_pos (e.y-O) pos
  have split₀ := Int.mul_ediv_add_emod (e.y-O) j.s.B
  have gn : g ≤ (e.y-O)/j.s.B := (Int.le_ediv_iff_mul_le pos).mpr (by omega)
  have nq : (e.y-O)/j.s.B < j.s.Q := (Int.ediv_lt_iff_lt_mul pos).mpr (by omega)
  have ng : (e.y-O)/j.s.B < g+224 := (Int.ediv_lt_iff_lt_mul pos).mpr (by rw [add_mul]; omega)
  have cast₀ : (n:ℤ) = (e.y-O)/j.s.B := Int.toNat_of_nonneg (by omega)
  rw [←cast₀] at gn nq ng split₀
  rw [mul_comm] at split₀
  let m := ((n:ℤ)-g).toNat
  have mc : (m:ℤ) = n-g := Int.toNat_of_nonneg (by omega)
  have cut : 32*(m/32)+m%32 = m := Nat.div_add_mod m 32
  have ray (l : ℕ) : (Locus.ray j.s (Nineteen.place j.s O n) false).place l = O+((n:ℤ)-l)*j.s.B := by
    simp only [Locus.ray,Nineteen.place,sign,Bool.false_eq_true,ite_false]
    ring
  refine q.near_exclude f init big (c:=true) (c':=false) (O:=O) (n:=n) (M:=m/32) (r:=m%32) (t:=t) diff (by omega)
    ?_ (by omega) (by omega) ?_ ?_ lo hi ?_
  · simp only [ite_true,Nineteen.place,Nat.cast_zero,zero_mul,add_zero]
    rw [abs_lt]
    omega
  · intro l hl
    refine ⟨(n:ℤ)-(32*l:ℕ),ray _,?_,?_⟩
    · unfold innerAddr; omega
    simp only [Bool.false_eq_true,ite_false]
    omega
  · rw [cut,ray,mc,show O+((n:ℤ)-(n-g))*j.s.B = x by rw [place]; ring]
    exact mem
  refine safe.imp_right (Or.imp_right fun far k small z s h => ?_)
  have away := far z s h
  rw [ray]
  have top : ((n:ℤ)-(32*(m/32)+k:ℕ))*j.s.B ≤ (g+32)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  rw [add_mul] at top
  rw [lt_abs]
  left
  omega

/-- Right end, the mirror statement. -/
theorem Urgent.near_no_foreign_right (q : e.Urgent k v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) {O : ℤ} (mem : belonging j.A O x t) (diff : e.y ≠ O)
    (side : e.y+((j.s.Q:ℤ)-1)*j.s.B ≤ x) (close : x < e.y+((j.s.Q:ℤ)+223)*j.s.B)
    (covers : O ≤ e.y+((j.s.Q:ℤ)-1)*j.s.B)
    (outer : addrAt j.A ⟨x,t⟩+200 ≤ center j.s)
    (lo : b ≤ t+100000000000*j.s.high) (hi : t ≤ v+60000000*j.s.high)
    (safe : t+3*j.s.high ≤ e.u ∨ t+20*j.s.high ≤ v ∨
      ∀ z s, hitAt j.s j.L j.h e.y e.a false z s → z+39*(j.s.B:ℤ) ≤ x) : False := by
  have size := q.core.size
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  obtain ⟨g,hg⟩ : ∃ g, g = addrAt j.A ⟨x,t⟩ := ⟨_,rfl⟩
  have place : x = O+g*j.s.B := by rw [hg]; exact sub_eq_iff_eq_add.mp mem.1
  rw [←hg] at outer
  have center₀ : center j.s = (j.s.Q:ℤ)/2 := rfl
  obtain ⟨E,hE⟩ : ∃ E, E = e.y+((j.s.Q:ℤ)-1)*j.s.B := ⟨_,rfl⟩
  have close' : x < E+224*j.s.B := by rw [hE]; linarith only [close]
  rw [←hE] at side covers
  let n := ((E-O)/j.s.B).toNat
  have low := Int.emod_nonneg (E-O) pos.ne'
  have high := Int.emod_lt_of_pos (E-O) pos
  have split₀ := Int.mul_ediv_add_emod (E-O) j.s.B
  have n0 : 0 ≤ (E-O)/j.s.B := Int.ediv_nonneg (by omega) pos.le
  have cast₀ : (n:ℤ) = (E-O)/j.s.B := Int.toNat_of_nonneg n0
  rw [←cast₀] at split₀
  rw [mul_comm] at split₀
  have gn : (n:ℤ) ≤ g := by
    by_contra! h
    have := mul_le_mul_of_nonneg_right (show g+1 ≤ (n:ℤ) by omega) pos.le
    rw [add_mul] at this
    omega
  have ng : g < n+225 := by
    by_contra! h
    have := mul_le_mul_of_nonneg_right h pos.le
    rw [add_mul] at this
    omega
  let m := (g-(n:ℤ)).toNat
  have mc : (m:ℤ) = g-n := Int.toNat_of_nonneg (by omega)
  have ray (l : ℕ) : (Locus.ray j.s (Nineteen.place j.s O n) true).place l = O+((n:ℤ)+l)*j.s.B := by
    simp only [Locus.ray,Nineteen.place,sign,ite_true]
    ring
  obtain ⟨M,r,M6,r32,cut,back⟩ : ∃ M r : ℕ, M ≤ 6 ∧ r ≤ 32 ∧ 32*M+r = m ∧ 32*M ≤ m := by
    by_cases h : m = 224
    · exact ⟨6,32,le_rfl,le_rfl,by omega,by omega⟩
    exact ⟨m/32,m%32,by omega,by omega,by omega,by omega⟩
  refine q.near_exclude f init big (c:=false) (c':=true) (O:=O) (n:=n) (M:=M) (r:=r) (t:=t) diff (by omega)
    ?_ M6 r32 ?_ ?_ lo hi ?_
  · simp only [Bool.false_eq_true,ite_false,Nineteen.place]
    rw [Nat.cast_sub (by omega : 1 ≤ j.s.Q),Nat.cast_one,←hE,abs_lt]
    omega
  · intro l hl
    refine ⟨(n:ℤ)+(32*l:ℕ),ray _,?_,?_⟩
    · unfold innerAddr; omega
    simp only [ite_true]
    omega
  · rw [cut,ray,mc,show O+((n:ℤ)+(g-n))*j.s.B = x by rw [place]; ring]
    exact mem
  refine safe.imp_right (Or.imp_right fun far k small z s h => ?_)
  have away := far z s h
  rw [ray]
  have top : (g-32)*j.s.B ≤ ((n:ℤ)+(32*M+k:ℕ))*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  rw [sub_mul] at top
  rw [lt_abs]
  right
  omega
end RecoveryWindow
end Stage
end
end Gacs.Paper.Frontier
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.near_no_foreign_left
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.near_no_foreign_right
