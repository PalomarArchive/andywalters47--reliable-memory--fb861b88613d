module

public import Finish.Pair
public import Mine.FrameFlank
public import Mine.FrameHome
public import Mine.LongInput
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

/-! The frame around an opening: outer columns l = L-2 and r = R+1. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Chain Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {i k : ℕ}
  {v a b t X T : Time} {r : Rims j.s}

/-- After X+23H no hit is in reach of any test of the row. -/
theorem Urgent.late_test (q : e.Urgent i v a b) (f : funded j.s) (c : Calendar e v b X)
    (on : k < j.s.Q) (from₀ : X+23*j.s.high ≤ t) (stop : t ≤ e.v) :
    guard j.M j.h (baseAt j.A e.y k) t true := by
  refine early_test f q.core.size q.first q.hit on ?_ stop fun y w _ _ im low _ => ?_
  · refine c.seen.trans (le_trans ?_ (add_le_add_left from₀ _))
    rw [add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by rw [←NNReal.coe_le_coe]; norm_num) zero_le) _
  have := (from₀.trans_lt low).trans (add_lt_add_left (c.last w im) _)
  rw [add_assoc,←add_mul] at this
  norm_num at this

theorem Urgent.frame (q : e.Urgent i v a b) (f : funded j.s) (cover : e.contained r)
    (wide : r.L+1 ≤ r.R) (l : 130 ≤ r.L) (h : r.R+130 ≤ j.s.Q)
    (c : Calendar e v b X) (last : T ≤ v+60000000*j.s.high) (seen : e.planted r a T)
    (long : X+23*j.s.high ≤ T) :
    Frame j e.y (r.L-2) (r.R+1) (X-2*j.s.high) X (X+23*j.s.high) T := by
  have H := high_pos j
  have width := r.middle (by omega) (by omega)
  unfold delta at width
  have old := c.old
  have two : 2*j.s.high ≤ X :=
    (mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans old
  have eq : X-2*j.s.high+2*j.s.high = X := tsub_add_cancel_of_le two
  have back {t : Time} (ht : X-2*j.s.high ≤ t) : X ≤ t+2*j.s.high := eq.ge.trans (add_le_add_left ht _)
  have xT : X ≤ T := le_self_add.trans long
  have order : X-2*j.s.high ≤ T := tsub_le_self.trans xT
  have ev : T ≤ e.v := last.trans q.room.le
  have rows (t) (ht : t ∈ Set.Icc (X-2*j.s.high) X) := q.old_row f c (back ht.1) ht.2
  have kept (n) (on : n < j.s.Q) (out : n < r.L ∨ r.R ≤ n) (t) (ht : t ∈ Set.Icc (X-2*j.s.high) T) :
      Kept e n t := q.kept f cover c last seen ⟨on,out⟩ (back ht.1) ht.2
  have tied (n) (on : n+1 < j.s.Q) (out : n+1 < r.L ∨ r.R ≤ n) (t)
      (ht : t ∈ Set.Icc (X-2*j.s.high) T) : joint j.A e.y t n :=
    q.kept_joint f cover c last seen on out (back ht.1) ht.2
  have run (n) (on : n < j.s.Q) (out : n < r.L ∨ r.R ≤ n) :
      MemberRun j.A (baseAt j.A e.y n) (X-2*j.s.high) T :=
    ⟨j.ground,order,fun t ht => (kept n on out t ht).live,fun t ht => (kept n on out t ht).test⟩
  have rim (m) (hm : onRim (r.L-2) (r.R+1) m) : m < j.s.Q ∧ (m < r.L ∨ r.R ≤ m) := by
    unfold onRim at hm
    omega
  have cold (n) (lo : 64 ≤ n) (hi : n+65 ≤ j.s.Q) (t) (ht : t ∈ Set.Icc (X-2*j.s.high) X) :
      (plate j e.y t n).frozen.val = 0 := by
    refine (rows t ht).2 n ?_
    unfold Stage.inside Twelve.reach delta
    omega
  have top (z : ℤ) (t) : Fourteen.height (atCell j.A ⟨z,t⟩).frozen ≤ 63 := by
    have := Set.mem_Icc.mp (atCell j.A ⟨z,t⟩).frozen.property
    unfold Twelve.reach delta at this
    unfold Fourteen.height
    omega
  refine ⟨by omega,by omega,by omega,by omega,eq.le,le_self_add,le_rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht m lo hi
    have on : m < j.s.Q := by omega
    exact ⟨((rows t ht).1.2.2 m on).2,placed_of_members (rows t ht).1 on,
      cold m (by omega) (by omega) t ht⟩
  · intro t ht m lo hi
    have on : m+1 < j.s.Q := by omega
    exact (rows t ht).1.1.1.2 m on
  · intro m lo hi t ht
    exact q.late_test f c (by omega) ht.1 (ht.2.trans ev)
  · exact fun m hm => run m (rim m hm).1 (rim m hm).2
  · exact fun m hm t ht => (kept m (rim m hm).1 (rim m hm).2 t ht).seat
  · exact fun t ht => tied _ (by omega) (by omega) t ht
  · exact fun t ht => tied _ (by omega) (by omega) t ht
  · exact fun m hm t ht => (kept m (rim m hm).1 (rim m hm).2 t ht).top
  · intro t ht pay pt
    refine paid_home (j:=j) (c:=fun n => baseAt j.A e.y (r.L-2-n)) (N:=63) (dir:=false)
      ?_ eq.le ?_ ?_ ?_ _ 0 (by have := top (baseAt j.A e.y (r.L-2)) t; exact (Nat.zero_add _).trans_le this) t ht pay pt rfl
    · intro n hn
      have := (j.pitch_next e.y (r.L-2-(n+1))).2
      rw [show r.L-2-(n+1)+1 = r.L-2-n by omega] at this
      exact this
    · exact fun n hn => run _ (by omega) (by omega)
    · intro n hn t ht
      have := tied (r.L-2-(n+1)) (by omega) (by omega) t ht
      unfold joint at this
      rw [show r.L-2-(n+1)+1 = r.L-2-n by omega] at this
      exact Thirteen.swap _ _ _ this
    · exact fun n hn t ht _ => cold _ (by omega) (by omega) t ht
  · intro t ht pay pt
    refine paid_home (j:=j) (c:=fun n => baseAt j.A e.y (r.R+1+n)) (N:=63) (dir:=true)
      ?_ eq.le ?_ ?_ ?_ _ 0 (by have := top (baseAt j.A e.y (r.R+1)) t; exact (Nat.zero_add _).trans_le this) t ht pay pt rfl
    · exact fun n hn => (j.pitch_next e.y (r.R+1+n)).1
    · exact fun n hn => run _ (by omega) (by omega)
    · exact fun n hn t ht => tied (r.R+1+n) (by omega) (by omega) t ht
    · exact fun n hn t ht _ => cold _ (by omega) (by omega) t ht

theorem axis_step {x y : Cell j.s} {dir : Bool} (link : siblings x y dir)
    (step : y.addr.val = x.addr.val+1) (hx : x.age.on < j.s.U-1) (hy : y.age.on < j.s.U-1) :
    |axis x-axis y| ≤ 1 := by
  have t := (link_facts _ _ _ link).1
  have order : Thirteen.ahead x y ∨ Thirteen.ahead y x := by
    rcases t with (⟨o,_⟩|⟨o,_⟩)|(⟨o,_⟩|⟨o,_⟩)
    · exact .inl o
    · exact .inr o
    · exact .inl o
    exact .inr o
  have both : (Thirteen.ahead x y ∧ y.age.on ≤ x.age.on ∧ x.age.on ≤ y.age.on+1) ∨
      (Thirteen.ahead y x ∧ x.age.on ≤ y.age.on ∧ y.age.on ≤ x.age.on+1) := by
    rcases order with o|o
    · exact .inl ⟨o,(pair_on (consistent_swap t) o).resolve_right fun h => hy.ne h.2⟩
    exact .inr ⟨o,(pair_on t o).resolve_right fun h => hx.ne h.2⟩
  unfold Thirteen.ahead at both
  unfold axis Seventeen.height
  have near : |centerDist x-centerDist y| ≤ 1 := by
    unfold centerDist
    rw [step]
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    rw [show x.addr.val-center j.s-(x.addr.val+1-center j.s) = -1 by ring]
    norm_num
  rw [abs_le] at near ⊢
  omega

/-- Along a joined young stretch the clocks differ by at most one per pitch. -/
theorem axis_span {x : ℤ} {m n : ℕ} (mn : m ≤ n)
    (seat : ∀ l, m ≤ l → l ≤ n → (plate j x t l).addr.val = (l:ℤ))
    (low : ∀ l, m ≤ l → l ≤ n → (plate j x t l).age.on < j.s.U-1)
    (tied : ∀ l, m ≤ l → l < n → joint j.A x t l) :
    |axis (plate j x t m)-axis (plate j x t n)| ≤ (n:ℤ)-m := by
  induction n, mn using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    have one := ih (fun l a b => seat l a (by omega)) (fun l a b => low l a (by omega))
      (fun l a b => tied l a (by omega))
    have two := axis_step (tied n h (by omega))
      (by
        change (plate j x t (n+1)).addr.val = (plate j x t n).addr.val+1
        rw [seat n h (by omega),seat (n+1) (by omega) le_rfl]; push_cast; ring)
      (low n h (by omega)) (low (n+1) (by omega) le_rfl)
    have := abs_sub_le (axis (plate j x t m)) (axis (plate j x t n)) (axis (plate j x t (n+1)))
    push_cast
    change |axis (plate j x t n)-axis (plate j x t (n+1))| ≤ 1 at two
    omega

/-- The clocks 62 pitches out, at every date after the damage. -/
theorem Urgent.gap_of (bound : RimBound) (q : e.Urgent i v a b) (f : funded j.s) (cover : e.contained r)
    (wide : r.L+1 ≤ r.R) (l : 130 ≤ r.L) (h : r.R+130 ≤ j.s.Q) (late : 300000000002*j.s.high < b)
    (kl : r.L ≤ k+1) (kr : k < r.R)
    (last : t ≤ v+60000000*j.s.high) (seen : e.planted r a t) (from₀ : v+23*j.s.high ≤ t) :
    |axis (plate j e.y t (k-62))-axis (plate j e.y t (k+63))| ≤ 125 := by
  obtain ⟨X,c⟩ := q.calendar late
  have big := q.core.size
  have width := r.middle (by omega) (by omega)
  unfold delta at width
  have xt : X+23*j.s.high ≤ t := (add_le_add_left c.before.le _).trans from₀
  have mid := bound f (q.frame f cover wide l h c last seen xt) t ⟨le_self_add.trans xt,le_rfl⟩
  have kept (n) (on : n < j.s.Q) (out : n < r.L ∨ r.R ≤ n) : Kept e n t :=
    q.kept f cover c last seen ⟨on,out⟩ ((le_self_add.trans xt).trans le_self_add) le_rfl
  have tied (n) (on : n+1 < j.s.Q) (out : n+1 < r.L ∨ r.R ≤ n) : joint j.A e.y t n :=
    q.kept_joint f cover c last seen on out ((le_self_add.trans xt).trans le_self_add) le_rfl
  have left := axis_span (j:=j) (x:=e.y) (t:=t) (show k-62 ≤ r.L-2 by omega)
    (fun n _ _ => (kept n (by omega) (by omega)).seat)
    (fun n _ _ => by have := (kept n (by omega) (by omega)).top; omega)
    (fun n _ _ => tied n (by omega) (by omega))
  have right := axis_span (j:=j) (x:=e.y) (t:=t) (show r.R+1 ≤ k+63 by omega)
    (fun n _ _ => (kept n (by omega) (by omega)).seat)
    (fun n _ _ => by have := (kept n (by omega) (by omega)).top; omega)
    (fun n _ _ => tied n (by omega) (by omega))
  rw [abs_le] at *
  omega
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.frame
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.gap_of
