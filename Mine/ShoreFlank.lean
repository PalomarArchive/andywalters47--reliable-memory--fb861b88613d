module

public import Mine.ShoreBrink
public import Mine.ShoreWarm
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

/-! Strikes that reach the end pitches, and colonies whose centre lies well inside our row. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Seventeen.Locus Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {a b s t u v w T : Time} {i k n m N : ℕ} {x y z O : ℤ}
  {r : Rims j.s}
namespace Urgent
variable (q : e.Urgent i v a b)
include q

/-- `edge_step` for a site that no hit disturbs and whose neighbours no hit disturbs, with the birth itself. -/
theorem flank_step (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R) {c dir : Bool} {g : ℤ}
    (diff : e.y ≠ O) (on : n < j.s.Q)
    (near : |Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)-Nineteen.place j.s O n| < (j.s.B:ℤ))
    (free₀ : ∀ z s, hitAt j.s j.L j.h e.y e.a false z s → z ∉ Ten.I j.s.B y true)
    (free : ∀ d z s, hitAt j.s j.L j.h e.y e.a false z s → z ∉ Ten.I j.s.B (Gap15.near j.A y d) true)
    (site : y = O+g*j.s.B)
    (close : |y-Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)| ≤ 50*(j.s.B:ℤ))
    (way : if dir then g+22 ≤ center j.s else center j.s+22 ≤ g)
    (none' : ∀ z, b ≤ z+10*j.s.high → z+3*j.s.high ≤ b → ¬belonging j.A O y z)
    (mem : belonging j.A O y t) (lo : b ≤ t+10*j.s.high) (hi : t ≤ v+60000000*j.s.high) :
    ∃ A u v', A+10*j.s.high = b ∧ Locus.Taken j.A y A t O u v' dir ∧ belonging j.A O (Gap15.near j.A y dir) u ∧
      j.rested y v' := by
  have size := q.core.size
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have scale : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have wide : (5000:ℤ)*j.s.B ≤ (j.s.next.B:ℤ) := by
    rw [(limits j.s).1]
    exact_mod_cast Nat.mul_le_mul_right j.s.B (show 5000 ≤ j.s.Q by omega)
  obtain ⟨w,u₀,eq,warm,past,wait,prior⟩ := q.near_absent f init big diff near
  obtain ⟨A,hA⟩ : ∃ A, A = w+299999999990*j.s.high := ⟨_,rfl⟩
  have Ab : A+10*j.s.high = b := by rw [hA,eq]; ring
  have wA : w ≤ A := by rw [hA]; exact le_self_add
  have At : A ≤ t := le_of_add_le_add_right (Ab.le.trans lo)
  obtain ⟨g₀,hg⟩ : ∃ g₀, g₀ = w+299999999997*j.s.high := ⟨_,rfl⟩
  have gA : g₀ = A+7*j.s.high := by rw [hg,hA]; ring
  have gb : g₀+3*j.s.high = b := by rw [gA,←Ab]; ring
  have Ag : A+j.s.high < g₀ := by
    rw [gA]
    exact add_lt_add_right (lt_of_eq_of_lt (one_mul _).symm (mul_lt_mul_of_pos_right (by norm_num) pos)) _
  rcases le_or_gt t g₀ with early|gt
  · exact (none' t lo ((add_le_add_left early _).trans gb.le) mem).elim
  have test (z : Time) (l : w < z+j.s.high) (h : z ≤ t) := q.site_test f eq warm (c:=c) (close.trans (by omega)) free₀ l (h.trans hi)
  have test' (d : Bool) (z : Time) (l : w < z+j.s.high) (h : z ≤ t) := q.site_test f eq warm (c:=c) (y:=Gap15.near j.A y d)
    (by
      have step : Gap15.near j.A y d = if d then y+j.s.B else y-j.s.B := rfl
      rw [abs_le] at close ⊢
      rw [step]
      cases d <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> omega) (free d) l (h.trans hi)
  have col : Loose j.A y A t := by
    refine ⟨j.ground,rfl,rfl,rfl,?_,?_,?_⟩
    · rw [two_mul] at warm
      exact (le_self_add.trans warm).trans wA
    · exact fun z h _ => test z ((wA.trans_lt h.1).trans_le le_self_add) h.2
    exact fun d u hu _ z zu uz => test' d z ((wA.trans hu.1).trans_lt uz) (zu.trans hu.2)
  have see : ∀ z ∈ Set.Icc A t, viewed j.A y z :=
    fun u hu z zu uz => test z ((wA.trans hu.1).trans_lt uz) (zu.trans hu.2)
  have reach := q.near_lee_dates eq hi
  have short : t ≤ A+reachSpan j.s := reach.trans (add_le_add_left wA _)
  have work := j.protocol f
  by_cases whole : Column.unbroken j.A y A t
  · exfalso
    have h := col.initial work.table whole mem Ag gt.le
    have before : A+j.A.M.P.upper < g₀ := Ag
    have seen := see g₀ ⟨le_self_add.trans Ag.le,gt.le⟩
    have seen' := see t ⟨At,le_rfl⟩
    by_cases now : (atCell j.A ⟨y,g₀⟩).kind = .member
    · exact none' g₀ (by rw [gA,←Ab,add_assoc]; exact add_le_add_right le_add_self _) gb.le
        (h.loose_current col work.table before le_rfl seen' seen now).1
    obtain ⟨hold⟩ := col.lifetime (z':=⟨y,t⟩) gt.le h.2.2 before le_rfl seen short
    have old := hold.old work.table now mem.2
    have beside : |y-Nineteen.place j.s O n| ≤ 51*(j.s.B:ℤ) := by
      rw [abs_le] at close ⊢
      rw [abs_lt] at near
      omega
    have calm := q.near_lee_past f near eq
    rw [←hg] at calm
    have cap : g₀ ≤ w+reachSpan j.s := gt.le.trans reach
    refine j.quiet_old f (calm y (by omega)) warm cap cap calm on (beside.trans (by omega)) past ?_ prior
      (h.loose_colony col work.table before le_rfl seen')
      ⟨h.2.2 _ ⟨le_rfl,gt.le⟩,now,old.trans (Nat.add_le_add_left hold.charges _)⟩
    rw [min_self]
    refine wait.trans ?_
    rw [hg]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  obtain ⟨u,v',k,birth⟩ := col.broken work.table j.orders (Gap15.within_J
    (short.trans (add_le_add_right (le_self_add.trans (inside_full j.s)) _))) (by
      have h := work.table.budget.cover
      unfold Gap15.lossJ at h
      omega) mem whole
  have child := birth.kept v' ⟨le_rfl,birth.latest⟩
  have copy := birth.grant.copy work.table col.width
  have parent : belonging j.A O (Gap15.near j.A y k) u := ⟨copy.2.1.trans child.1,copy.2.2.1.trans child.2⟩
  have z := (birth.grant.issued child.2 work.heal).2.2.1.2.2.1
  change directionOK k (j.fields.repair _).toActor.toCell at z
  rw [j.fields.actor] at z
  have q' : (j.A.F (j.A.h (Gap15.near j.A y k) u)).addr.val = g+sign k :=
    matchPitch (c:=atCell j.A ⟨Gap15.near j.A y k,u⟩) site parent.1 (sign k) (by
      unfold Gap15.near
      change Ten.shift y k j.s.B = _
      cases k <;> simp [Ten.shift,sign,sub_eq_add_neg])
  have center₁ : center (atLevel p.base j.n) = center j.s := rfl
  have same : k = dir := by
    unfold directionOK towards at z
    rw [q'] at z
    cases dir <;> cases k <;> simp [sign,delta,abs_le] at z way ⊢ <;> omega
  subst k
  refine ⟨A,u,v',Ab,birth,parent,j.rest_of_birth f birth (a:=w) ?_ fun z h => test z (h.1.trans_le le_self_add)
    (h.2.trans ((le_self_add.trans birth.read).trans birth.latest))⟩
  refine le_trans ?_ birth.first.le
  rw [hA]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _

/-- The pen with one full wall on a range of sites next to our row. -/
def range_pen (f : funded j.s) (c : Bool) {lo hi : ℤ} {b' : Time} (low : e.y-20*(j.s.B:ℤ) ≤ lo)
    (high : hi ≤ e.y+((j.s.Q:ℤ)+20)*j.s.B) (small : hi ≤ lo+21*(j.s.B:ℤ)) (last : T ≤ v+60000000*j.s.high)
    (full : ∀ x ∈ Set.Ico lo hi, Gap15.near j.A x c ∉ Set.Ico lo hi → ∀ u ∈ Set.Icc (v+22*j.s.high) T,
      ¬hosted j.A O (Gap15.near j.A x c) u)
    (stuck : ∀ x ∈ Set.Ico lo hi, ∀ u, hosted j.A O x u → ¬endCell (!c) (atCell j.A ⟨x,u⟩).toHead)
    (bT : b' ≤ T) (wall : ∀ x ∈ Set.Ico lo hi, Gap15.near j.A x (!c) ∉ Set.Ico lo hi →
      ∀ u ∈ Set.Icc (v+22*j.s.high) b', hosted j.A O (Gap15.near j.A x (!c)) u →
      ¬Seventeen.durable (atCell j.A ⟨Gap15.near j.A x (!c),u⟩) 40000) :
    SidePen j.fields (Set.Ico lo hi) c O (v+20*j.s.high) (v+22*j.s.high) b' := by
  have size := q.core.size
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have area := near_area (by omega : 4000 ≤ j.s.Q) q.hit q.room
  have ready : 2*j.A.M.P.upper ≤ v+20*j.s.high :=
    le_trans (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 20) zero_le) le_add_self
  have up : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have wide (y : ℤ) (h : y ∈ Set.Icc (e.y-22*(j.s.B:ℤ)) (e.y+((j.s.Q:ℤ)+22)*j.s.B)) :
      y ∈ Set.Icc (e.y-40*j.M.B) (e.y+((j.s.Q:ℤ)+40)*j.M.B) := by
    change y ∈ Set.Icc (e.y-40*(j.s.B:ℤ)) (e.y+((j.s.Q:ℤ)+40)*j.s.B)
    rw [Set.mem_Icc,add_mul] at h ⊢
    omega
  have by₁ (y : ℤ) (h : y ∈ Set.Icc (e.y-20*(j.s.B:ℤ)) (e.y+((j.s.Q:ℤ)+20)*j.s.B)) (c : Bool) :
      Gap15.near j.A y c ∈ Set.Icc (e.y-22*(j.s.B:ℤ)) (e.y+((j.s.Q:ℤ)+22)*j.s.B) := by
    rw [Set.mem_Icc,add_mul] at h ⊢
    have step : Gap15.near j.A y c = if c then y+j.s.B else y-j.s.B := rfl
    rw [step]
    cases c <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
  have mid (y : ℤ) (h : y ∈ Set.Icc (e.y-20*(j.s.B:ℤ)) (e.y+((j.s.Q:ℤ)+20)*j.s.B)) :
      y ∈ Set.Icc (e.y-22*(j.s.B:ℤ)) (e.y+((j.s.Q:ℤ)+22)*j.s.B) := by
    rw [Set.mem_Icc,add_mul] at h ⊢; omega
  have inI (y : ℤ) (h : y ∈ Set.Ico lo hi) : y ∈ Set.Icc (e.y-20*(j.s.B:ℤ)) (e.y+((j.s.Q:ℤ)+20)*j.s.B) :=
    ⟨low.trans h.1,h.2.le.trans high⟩
  have seen (y : ℤ) (h : y ∈ Set.Icc (e.y-22*(j.s.B:ℤ)) (e.y+((j.s.Q:ℤ)+22)*j.s.B)) (z : Time)
      (l : v+20*j.s.high < z+j.s.high) (r₀ : z ≤ T) :
      Fifteen.tested j.A ⟨y,z⟩ ∧ guard j.A.M j.A.h y z true :=
    area.testedAt ready (wide y h) l (r₀.trans last)
  have col (y : ℤ) (h : y ∈ Set.Icc (e.y-20*(j.s.B:ℤ)) (e.y+((j.s.Q:ℤ)+20)*j.s.B)) (b : Time) (bT : b ≤ T) :
      Locus.Column j.A y (v+20*j.s.high) b := by
    refine ⟨j.ground,rfl,rfl,rfl,?_,?_,?_⟩
    · rw [two_mul] at ready
      exact le_self_add.trans ready
    · exact fun u k _ => (seen y (mid y h) u (k.1.trans_le le_self_add) (k.2.trans bT))
    intro c u k z l r₀
    exact seen _ (by₁ y h c) z (k.1.trans_lt r₀) (l.trans (k.2.trans bT))
  have lag : 3*j.A.M.P.upper ≤ 46*j.A.M.P.upper := by gcongr; norm_num
  have hot : v+20*j.s.high+j.s.high < v+22*j.s.high := by
    rw [add_assoc,←add_one_mul]
    exact add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num) up) _
  have reach : T ≤ v+20*j.s.high+Locus.reachSpan j.s := by
    refine last.trans (add_le_add le_self_add ?_)
    unfold Locus.reachSpan
    exact mul_le_mul_of_nonneg_right (by
      have s₀ : (6:Time) ≤ j.s.Q := by exact_mod_cast (show 6 ≤ j.s.Q by omega)
      exact le_trans (by norm_num : (60000000:Time) ≤ 10000000*6)
        (mul_le_mul_of_nonneg_left s₀ (by norm_num))) zero_le
  have big : 100000 ≤ j.s.Q := (show 100000 ≤ 100000000000 by decide).trans size
  have pen (b : Time) (bT : b ≤ T) (wall : ∀ x ∈ Set.Ico lo hi, Gap15.near j.A x (!c) ∉ Set.Ico lo hi →
      ∀ u ∈ Set.Icc (v+22*j.s.high) b, hosted j.A O (Gap15.near j.A x (!c)) u →
      ¬Seventeen.durable (atCell j.A ⟨Gap15.near j.A x (!c),u⟩) 40000) :
      SidePen j.fields (Set.Ico lo hi) c O (v+20*j.s.high) (v+22*j.s.high) b := by
    refine ⟨⟨⟨⟨j.ground,?_,fun y h z l r₀ => seen y (mid y (inI y h)) z (l.trans_lt (lt_add_of_pos_right _ up))
        (r₀.trans bT)⟩,fun y h => ⟨lag.trans le_add_self,?_⟩⟩,j.protocol f,actualStrict j,j.orders,rfl,
      (limits j.s).2.2.2.2,big⟩,hot,bT.trans reach,fun y h => col y (inI y h) b bT,?_,
      fun y h out u hu => full y h out u ⟨hu.1,hu.2.trans bT⟩,wall,stuck⟩
    · rintro y ⟨r₀,r₁⟩ z ⟨u₀,u₁⟩
      change |y-z| < 21*(j.s.B:ℤ)
      rw [abs_lt]
      omega
    · intro z touch w prev stop
      have after : v+20*j.s.high < w := lt_of_add_lt_add_right ((add_le_add_right lag _).trans_lt prev)
      refine seen z ?_ w (after.trans_le le_self_add) (stop.trans bT)
      rcases touch with rfl|⟨c,rfl⟩
      · exact mid _ (inI _ h)
      exact by₁ y (inI y h) c
    intro y h c z k
    exact area.viewAt ready (wide _ (by₁ y (inI y h) c)) ⟨k.1,k.2.trans (bT.trans last)⟩
  exact pen b' bT wall

set_option maxHeartbeats 3000000 in
/-- Colonies whose centre is 22 or more pitches inside our end, when the strike reaches the end pitches. The site g-1 is the
first that no hit disturbs. Five quick births outside it would need more time than the forged depth lasts, so the
colony stays within the range I and is gone after 6596 dwells. -/
theorem flank_none (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R) {c : Bool} {g : ℕ} {lo hi : ℤ}
    (diff : e.y ≠ O) (on : n < j.s.Q)
    (near : |Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)-Nineteen.place j.s O n| < (j.s.B:ℤ))
    (edge : if c then (n:ℤ)+22 ≤ center j.s else center j.s+22 ≤ (n:ℤ)) (one : 1 ≤ g)
    (away : ∀ z s, hitAt j.s j.L j.h e.y e.a false z s →
      41*(j.s.B:ℤ) ≤ 10*((z-(O+((n:ℤ)-((g-1:ℕ):ℤ)*sign c)*j.s.B))*sign c))
    (low : e.y-20*(j.s.B:ℤ) ≤ lo) (high : hi ≤ e.y+((j.s.Q:ℤ)+20)*j.s.B) (small : hi ≤ lo+21*(j.s.B:ℤ))
    (last : T ≤ v+60000000*j.s.high)
    (full : ∀ x ∈ Set.Ico lo hi, Gap15.near j.A x c ∉ Set.Ico lo hi → ∀ u ∈ Set.Icc (v+22*j.s.high) T,
      ¬hosted j.A O (Gap15.near j.A x c) u)
    (stuck : ∀ x ∈ Set.Ico lo hi, ∀ u, hosted j.A O x u → ¬endCell (!c) (atCell j.A ⟨x,u⟩).toHead)
    (inside : O+((n:ℤ)-((g+3:ℕ):ℤ)*sign c)*j.s.B ∈ Set.Ico lo hi)
    (rim : ∀ x ∈ Set.Ico lo hi, Gap15.near j.A x (!c) ∉ Set.Ico lo hi → ∀ h : ℤ, Gap15.near j.A x (!c) = O+h*j.s.B →
      h = (n:ℤ)-((g+4:ℕ):ℤ)*sign c) (few : g ≤ 26) :
    (∀ t, b ≤ t+10*j.s.high → t ≤ T → ∀ m : ℕ, g+4 ≤ m → m ≤ 30 →
      ¬belonging j.A O (O+((n:ℤ)-(m:ℤ)*sign c)*j.s.B) t) ∧
    ∀ x ∈ Set.Ico lo hi, ∀ t ∈ Set.Icc (v+22*j.s.high+6596*j.s.high) T, ¬belonging j.A O x t := by
  have size := q.core.size
  have scale : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have center₀ : center j.s = (j.s.Q:ℤ)/2 := rfl
  have up : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have tick : 0 < j.s.low/4 := div_pos (limits j.s).2.2.1 (by norm_num)
  have place : Nineteen.place j.s e.y (if c then 0 else j.s.Q-1) =
      if c then e.y else e.y+(j.s.Q:ℤ)*j.s.B-j.s.B := by
    unfold Nineteen.place
    cases c
    · simp only [Bool.false_eq_true,ite_false]
      rw [Nat.cast_sub (by omega : 1 ≤ j.s.Q),Nat.cast_one]; ring
    simp
  have line (m : ℕ) : O+((n:ℤ)-(m:ℤ)*sign c)*(j.s.B:ℤ) = Nineteen.place j.s O n-((m:ℤ)*j.s.B)*sign c := by
    unfold Nineteen.place; ring
  have wide (m : ℕ) (h : m ≤ 32) : 0 ≤ (m:ℤ)*j.s.B ∧ (m:ℤ)*j.s.B ≤ 32*j.s.B :=
    ⟨by positivity,mul_le_mul_of_nonneg_right (by omega) scale.le⟩
  have next (m : ℕ) : Gap15.near j.A (O+((n:ℤ)-((m+1:ℕ):ℤ)*sign c)*j.s.B) c = O+((n:ℤ)-(m:ℤ)*sign c)*j.s.B := by
    unfold Gap15.near
    change Ten.shift _ c j.s.B = _
    push_cast
    cases c <;> simp [Ten.shift,sign] <;> ring
  have next' (m : ℕ) : Gap15.near j.A (O+((n:ℤ)-(m:ℤ)*sign c)*j.s.B) (!c) = O+((n:ℤ)-((m+1:ℕ):ℤ)*sign c)*j.s.B := by
    unfold Gap15.near
    change Ten.shift _ (!c) j.s.B = _
    push_cast
    cases c <;> simp [Ten.shift,sign] <;> ring
  have gap (m : ℕ) (h : g ≤ m+1) (z : ℤ) (s : Time) (hit : hitAt j.s j.L j.h e.y e.a false z s) :
      41*(j.s.B:ℤ)+10*(((m:ℤ)-((g-1:ℕ):ℤ))*j.s.B) ≤ 10*((z-(O+((n:ℤ)-(m:ℤ)*sign c)*j.s.B))*sign c) := by
    have far := away z s hit
    have split : (z-(O+((n:ℤ)-(m:ℤ)*sign c)*(j.s.B:ℤ)))*sign c =
        (z-(O+((n:ℤ)-((g-1:ℕ):ℤ)*sign c)*j.s.B))*sign c+((m:ℤ)-((g-1:ℕ):ℤ))*j.s.B := by
      cases c <;> simp only [sign,Bool.false_eq_true,ite_true,ite_false] <;> ring
    rw [split]
    omega
  have safe (m : ℕ) (h : g ≤ m+1) (z : ℤ) (s : Time) (hit : hitAt j.s j.L j.h e.y e.a false z s) :
      z ∉ Ten.I j.s.B (O+((n:ℤ)-(m:ℤ)*sign c)*j.s.B) true := by
    intro loc
    have far := gap m h z s hit
    have more : 0 ≤ ((m:ℤ)-((g-1:ℕ):ℤ))*j.s.B := mul_nonneg (by omega) scale.le
    rw [Ten.in_I] at loc
    generalize O+((n:ℤ)-(m:ℤ)*sign c)*(j.s.B:ℤ) = y at loc far
    simp only [ite_true] at loc
    cases c <;> simp only [sign,Bool.false_eq_true,ite_true,ite_false] at far <;> omega
  have born (m : ℕ) (m₀ : g ≤ m+1) (m₁ : m+1 ≤ 30) (t : Time) (l : b ≤ t+10*j.s.high) (h : t ≤ T)
      (own : belonging j.A O (O+((n:ℤ)-((m+1:ℕ):ℤ)*sign c)*j.s.B) t) :
      ∃ A u v', A+10*j.s.high = b ∧ Locus.Taken j.A (O+((n:ℤ)-((m+1:ℕ):ℤ)*sign c)*j.s.B) A t O u v' c ∧
        belonging j.A O (O+((n:ℤ)-(m:ℤ)*sign c)*j.s.B) u ∧ j.rested (O+((n:ℤ)-((m+1:ℕ):ℤ)*sign c)*j.s.B) v' := by
    have h₀ := q.flank_step f init big (c:=c) (dir:=c) diff on near (safe (m+1) (by omega)) (by
        intro d z s hit
        by_cases same : d = c
        · subst d
          rw [next]
          exact safe m m₀ z s hit
        obtain rfl : d = !c := by cases d <;> cases c <;> simp_all
        rw [next']
        exact safe (m+1+1) (by omega) z s hit) rfl (by
        have w := wide (m+1) (by omega)
        rw [line,abs_le]
        rw [abs_lt] at near
        cases c <;> simp only [sign,Bool.false_eq_true,ite_true,ite_false] at near ⊢ <;> omega) (by
        cases c <;> simp only [sign,Bool.false_eq_true,ite_true,ite_false] at edge ⊢ <;> omega) (by
        intro z l h own
        refine q.past_inner f init big (c:=c) (m:=m+1) diff on near edge (by omega) own
          (l.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _))
          ?_
        rcases q.land.choice with same|gone
        · exact .inl (h.trans same.le)
        exact .inr ((add_le_add_left (le_self_add.trans h) _).trans gone.le)) own l (h.trans last)
    rwa [next] at h₀
  -- the letters near Finish are excluded by the past of the row
  have aged (t : Time) (l : b ≤ t+10*j.s.high) (h : t ≤ T)
      (own : hosted j.A O (O+((n:ℤ)-((g+4:ℕ):ℤ)*sign c)*j.s.B) t)
      (kind : (atCell j.A ⟨O+((n:ℤ)-((g+4:ℕ):ℤ)*sign c)*j.s.B,t⟩).kind ≠ .member) :
      ¬Seventeen.durable (atCell j.A ⟨O+((n:ℤ)-((g+4:ℕ):ℤ)*sign c)*j.s.B,t⟩) 40000 := by
    intro old
    obtain ⟨w,u₀,eq,warm,past,wait,prior⟩ := q.near_absent f init big diff near
    have reach := q.near_lee_dates eq (h.trans last)
    have late : w+299999999990*j.s.high ≤ t := by
      refine le_of_add_le_add_right (a:=10*j.s.high) (le_trans (le_of_eq ?_) l)
      rw [eq]; ring
    refine j.quiet_old f (q.near_lee_quiet f near (by omega) eq (h.trans last) ?_) warm reach (c:=w+299999999997*j.s.high)
      ?_ (q.near_lee_past f near eq) on ?_ past ?_ prior own.2
      ⟨own.1,kind,(old.resolve_left kind).trans (Nat.add_le_add_left (by omega) _)⟩
    · intro z s hit
      have far := gap (g+4) (by omega) z s hit
      have more : ((g+4:ℕ):ℤ)-((g-1:ℕ):ℤ) = 5 := by omega
      rw [more] at far
      omega
    · unfold Locus.reachSpan
      refine add_le_add_right (mul_le_mul_of_nonneg_right ?_ zero_le) _
      exact_mod_cast (show 299999999997 ≤ 10000000*j.s.Q by omega)
    · have w := wide (g+4) (by omega)
      rw [line,abs_le]
      cases c <;> simp only [sign,Bool.false_eq_true,ite_true,ite_false] <;> omega
    refine wait.trans (le_min (le_trans ?_ late) ?_) <;>
      exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have early (u : Time) (h : v+22*j.s.high ≤ u) : b ≤ u+10*j.s.high :=
    ((q.land.drySide.le.trans le_self_add).trans h).trans le_self_add
  have hostAt (x : ℤ) (u : Time) (own : hosted j.A O x u) : ∃ h : ℤ, x = O+h*j.s.B :=
    ⟨index (atCell j.A ⟨x,u⟩).toHead,sub_eq_iff_eq_add.mp own.2⟩
  have wall (T' : Time) (le : T' ≤ T) (none' : ∀ u, b ≤ u+10*j.s.high → u ≤ T' →
      ¬belonging j.A O (O+((n:ℤ)-((g+4:ℕ):ℤ)*sign c)*j.s.B) u) : ∀ x ∈ Set.Ico lo hi, Gap15.near j.A x (!c) ∉ Set.Ico lo hi →
      ∀ u ∈ Set.Icc (v+22*j.s.high) T', hosted j.A O (Gap15.near j.A x (!c)) u →
      ¬Seventeen.durable (atCell j.A ⟨Gap15.near j.A x (!c),u⟩) 40000 := by
    intro x loc out u hu own
    obtain ⟨h,eq⟩ := hostAt _ _ own
    have at' := rim x loc out h eq
    rw [at'] at eq
    rw [eq] at own ⊢
    by_cases mem : (atCell j.A ⟨O+((n:ℤ)-((g+4:ℕ):ℤ)*sign c)*j.s.B,u⟩).kind = .member
    swap
    · exact aged u (early u hu.1) (hu.2.trans le) own mem
    refine (none' u (early u hu.1) hu.2 ((q.near_named f hu.1 ((hu.2.trans le).trans last) ?_ mem).1 own)).elim
    have w := wide (g+4) (by omega)
    rw [line,Set.mem_Icc,add_mul]
    rw [place,abs_lt] at near
    have full₀ : 0 ≤ (j.s.Q:ℤ)*j.s.B := by positivity
    cases c <;> simp only [sign,Bool.false_eq_true,ite_true,ite_false] at near ⊢ <;> omega
  have none' : ∀ N : ℕ, ∀ t, b ≤ t+10*j.s.high → t ≤ T → t < (N:Time)*(j.s.low/4) → ∀ m : ℕ, g+4 ≤ m → m ≤ 30 →
      ¬belonging j.A O (O+((n:ℤ)-(m:ℤ)*sign c)*j.s.B) t := by
    intro N
    induction N with
    | zero => intro t _ _ h; simp at h
    | succ N ih =>
      intro t l h stamp m m₀ m₁ own
      obtain ⟨m,rfl⟩ : ∃ m', m = m'+1 := ⟨m-1,by omega⟩
      obtain ⟨A,u,v',Ab,birth,par,rest⟩ := born m (by omega) m₁ t l h own
      have Au (u : Time) (h : A < u) : b ≤ u+10*j.s.high := Ab.ge.trans (add_le_add_left h.le _)
      have ut : u ≤ t := (le_self_add.trans birth.read).trans birth.latest
      have before (w : Time) (wu : w ≤ u) : w < (N:Time)*(j.s.low/4) := by
        have h := ((add_le_add_left wu _).trans (birth.read.trans birth.latest)).trans_lt stamp
        rw [Nat.cast_succ,add_mul,one_mul] at h
        exact lt_of_add_lt_add_right h
      by_cases outer : g+4 ≤ m
      · exact ih u (Au u birth.first) (ut.trans h) (before u le_rfl) m outer (by omega) par
      obtain rfl : m = g+3 := by omega
      rcases le_or_gt (v+66*j.s.high) u with late|soon
      · have pen := q.range_pen f c low high small last full stuck (ut.trans h) (wall u (ut.trans h) (fun w l h' =>
          ih w l ((h'.trans ut).trans h) (before w h') (g+4) le_rfl (by omega)))
        have offered := (birth.grant.issued (birth.kept v' ⟨le_rfl,birth.latest⟩).2 (j.protocol f).heal).2.2.2.1
        rw [next] at offered
        refine pen.no_wish inside ?_ le_rfl par.2 offered par.1
        change v+22*j.s.high+44*j.s.high ≤ u
        rw [add_assoc,←add_mul]
        exact (by norm_num : v+(22+44)*j.s.high = v+66*j.s.high).le.trans late
      obtain ⟨A₃,u₃,v₃,e₃,b₃,p₃,r₃⟩ := born (g+2) (by omega) (by omega) u (Au u birth.first) (ut.trans h) par
      have same {A' : Time} (h : A'+10*j.s.high = b) : A = A' := add_right_cancel (Ab.trans h.symm)
      obtain rfl := same e₃
      have t₃ : u₃ ≤ T := ((le_self_add.trans b₃.read).trans b₃.latest).trans (ut.trans h)
      obtain ⟨A₂,u₂,v₂,e₂,b₂,p₂,r₂⟩ := born (g+1) (by omega) (by omega) u₃ (Au u₃ b₃.first) t₃ p₃
      obtain rfl := same e₂
      have t₂ : u₂ ≤ T := ((le_self_add.trans b₂.read).trans b₂.latest).trans t₃
      obtain ⟨A₁,u₁,v₁,e₁,b₁,p₁',r₁⟩ := born g (by omega) (by omega) u₂ (Au u₂ b₂.first) t₂ p₂
      obtain rfl := same e₁
      have t₁ : u₁ ≤ T := ((le_self_add.trans b₁.read).trans b₁.latest).trans t₂
      obtain ⟨g',hg⟩ : ∃ g', g = g'+1 := ⟨g-1,by omega⟩
      rw [show O+((n:ℤ)-(g:ℤ)*sign c)*(j.s.B:ℤ) = O+((n:ℤ)-((g'+1:ℕ):ℤ)*sign c)*j.s.B by rw [hg]] at p₁'
      obtain ⟨A₀,u₀,v₀,e₀,b₀,_,r₀⟩ := born g' (by omega) (by omega) u₁ (Au u₁ b₁.first) t₁ p₁'
      obtain rfl := same e₀
      rw [←hg] at r₀
      have uv {x : ℤ} {A t u v : Time} (h : Locus.Taken j.A x A t O u v c) : u ≤ v := le_self_add.trans h.read
      have o₀ : v₀ ≤ v₁ := b₀.latest.trans (uv b₁)
      have o₁ : v₁ ≤ v₂ := b₁.latest.trans (uv b₂)
      have o₂ : v₂ ≤ v₃ := b₂.latest.trans (uv b₃)
      have o₃ : v₃ ≤ v' := b₃.latest.trans (uv birth)
      obtain ⟨w,_,eq,warm,_⟩ := q.near_absent f init big diff near
      have old : w+132*j.s.high ≤ A := by
        refine le_of_add_le_add_right (a:=10*j.s.high) ?_
        rw [Ab,eq,add_assoc,←add_mul]
        exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
      have test (m : ℕ) (m₀ : g ≤ m+1) (m₁ : m ≤ 30) (t' : Time) (l : w ≤ t') (h' : t' ≤ T) :=
        q.site_test f eq warm (c:=c) (y:=O+((n:ℤ)-(m:ℤ)*sign c)*j.s.B) (by
          have w := wide m (by omega)
          rw [line,abs_le]
          rw [abs_lt] at near
          cases c <;> simp only [sign,Bool.false_eq_true,ite_true,ite_false] at near ⊢ <;> omega) (safe m m₀)
          (l.trans_lt (lt_add_of_pos_right _ up)) (h'.trans last)
      have base₀ : A ≤ v₀ := b₀.first.le.trans (uv b₀)
      have end₃ : v₃ ≤ T := b₃.latest.trans (ut.trans h)
      have one' := j.rest_gap (x:=O+((n:ℤ)-((g+1:ℕ):ℤ)*sign c)*j.s.B) (k:=c) (a:=w) (by rw [next]; exact r₀) r₁
        (by rw [next']; exact r₂) o₀ o₁ (fun t l h => test (g+1) (by omega) (by omega) t l
          (h.trans (o₁.trans (o₂.trans end₃)))) (old.trans (base₀.trans (o₀.trans o₁)))
      have two' := j.rest_gap (x:=O+((n:ℤ)-((g+2+1:ℕ):ℤ)*sign c)*j.s.B) (k:=c) (a:=w) (by rw [next]; exact r₂) r₃
        (by rw [next']; exact rest) o₂ o₃ (fun t l h => test (g+2+1) (by omega) (by omega) t l (h.trans end₃))
        (old.trans (base₀.trans (o₀.trans (o₁.trans (o₂.trans o₃)))))
      have done : A+124*j.s.high < A+97*j.s.high := by
        calc A+124*j.s.high ≤ v₀+62*j.s.high+62*j.s.high := by
              rw [add_assoc,←add_mul]
              exact (by norm_num : A+124*j.s.high = A+(62+62)*j.s.high).le.trans (add_le_add_left base₀ _)
          _ ≤ v₂+62*j.s.high := add_le_add_left one' _
          _ ≤ v' := two'
          _ < u+j.s.high := birth.early
          _ ≤ v+66*j.s.high+j.s.high := add_le_add_left soon.le _
          _ ≤ b+20*j.s.high+66*j.s.high+j.s.high := by gcongr; exact q.land.room
          _ = A+97*j.s.high := by rw [←Ab]; ring
      exact (lt_of_add_lt_add_left done).not_ge (mul_le_mul_of_nonneg_right (by norm_num) zero_le)
  have all : ∀ t, b ≤ t+10*j.s.high → t ≤ T → ∀ m : ℕ, g+4 ≤ m → m ≤ 30 →
      ¬belonging j.A O (O+((n:ℤ)-(m:ℤ)*sign c)*j.s.B) t := by
    intro t l h
    obtain ⟨N,hN⟩ := Archimedean.arch (t+j.s.low/4) tick
    rw [nsmul_eq_mul] at hN
    exact none' N t l h ((lt_add_of_pos_right _ tick).trans_le hN)
  refine ⟨all,fun x loc t ht mem => ?_⟩
  have ht' : v+22*j.s.high ≤ t := le_self_add.trans ht.1
  refine (q.range_pen f c low high small last full stuck le_rfl (wall T le_rfl fun u l h => all u l h (g+4) le_rfl
    (by omega))).cleared (actualPurge j) loc ht.1 ht.2 ((q.near_named f ht' (ht.2.trans last) ?_ mem.2).2 mem) (.inl mem.2)
  change x ∈ Set.Icc (e.y-40*(j.s.B:ℤ)) (e.y+((j.s.Q:ℤ)+40)*j.s.B)
  rw [Set.mem_Icc]
  rw [add_mul] at high ⊢
  exact ⟨by have := loc.1; omega,by have := loc.2; omega⟩
end Urgent
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.flank_none
