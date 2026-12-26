module

public import Mine.ShoreLoose
public import Mine.ShoreSolid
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

/-! Strikes that come within five pitches of the reached end. When not every struck pitch is one of the last 21, every hit
is more than 4.1 pitches from that end. Then the pitches beyond it pass their own tests all the time, and the site they
share with our end pitch is empty or ours while the strike lasts. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Seventeen.Locus Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {a b c t u v w T : Time} {i k n m : ℕ} {x y O : ℤ}

/-- Every hit is more than 4.1 pitches inside the left end (c true) or the right end. -/
def Apart (e : j.RecoveryWindow) (c : Bool) : Prop :=
  ∀ z s, hitAt j.s j.L j.h e.y e.a false z s →
    if c then 10*e.y+41*(j.s.B:ℤ) < 10*z else 10*z < 10*e.y+10*((j.s.Q:ℤ)*j.s.B)-41*j.s.B

/-- The site x is more than m pitches beyond the left end (c true) or at least m beyond the right end. -/
def Beyond (e : j.RecoveryWindow) (c : Bool) (m x : ℤ) : Prop :=
  if c then x+m*j.s.B < e.y else e.y+(j.s.Q:ℤ)*j.s.B+m*j.s.B ≤ x

/-- One struck pitch 21 or more from the left end keeps all hits 4.1 pitches away from it. -/
theorem apart_left (far : 21 ≤ k) (struck : e.scar k) : e.Apart true := by
  intro z s hit
  obtain ⟨y,u,at',loc⟩ := struck
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have near := near_hits at' hit
  have wide : 21*(j.s.B:ℤ) ≤ (k:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  rw [Ten.in_I] at loc
  unfold Nineteen.place at loc
  rw [abs_lt] at near
  simp only [ite_true] at loc ⊢
  omega

/-- The mirror statement for the right end. -/
theorem apart_right (far : k+22 ≤ j.s.Q) (struck : e.scar k) : e.Apart false := by
  intro z s hit
  obtain ⟨y,u,at',loc⟩ := struck
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have near := near_hits at' hit
  have wide : ((k:ℤ)+22)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by omega) pos.le
  rw [Ten.in_I] at loc
  unfold Nineteen.place at loc
  rw [abs_lt] at near
  rw [add_mul] at wide
  simp only [ite_true,Bool.false_eq_true,ite_false] at loc ⊢
  omega

/-- No hit disturbs a site beyond that end. -/
theorem Apart.away {c : Bool} (h : e.Apart c) (out : e.Beyond c 0 y) (z : ℤ) (s : Time)
    (hit : hitAt j.s j.L j.h e.y e.a false z s) : z ∉ Ten.I j.s.B y true := by
  intro loc
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have far := h z s hit
  rw [Ten.in_I] at loc
  unfold Beyond at out
  cases c <;> simp only [Bool.false_eq_true,ite_true,ite_false,zero_mul,add_zero] at far out loc <;> omega

namespace Urgent
variable (q : e.Urgent i v a b)
include q

/-- A site near one of our ends passes its tests whenever no hit disturbs it. -/
theorem site_test (f : funded j.s) (eq : b = w+300000000000*j.s.high) (warm : 2*j.s.high ≤ w) {c : Bool}
    (close : |y-Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)| ≤ 60*(j.s.B:ℤ))
    (away : ∀ z s, hitAt j.s j.L j.h e.y e.a false z s → z ∉ Ten.I j.s.B y true)
    (lo : w < u+j.s.high) (hi : u ≤ v+60000000*j.s.high) :
    Fifteen.tested j.A ⟨y,u⟩ ∧ Fourteen.guard j.A.M j.A.h y u true := by
  have size := q.core.size
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have wide : (5000:ℤ)*j.s.B ≤ (j.s.next.B:ℤ) := by
    rw [(limits j.s).1]
    exact_mod_cast Nat.mul_le_mul_right j.s.B (show 5000 ≤ j.s.Q by omega)
  have on : (if c then 0 else j.s.Q-1) < j.s.Q := by split <;> omega
  have g : Fourteen.guard j.A.M j.A.h y u true := by
    apply Fourteen.cover
    rintro t l h ⟨z,loc,bad⟩
    change z ∈ Ten.I j.s.B y true at loc
    change u < t+4*j.s.high at l
    change t ≤ u+3*j.s.high at h
    refine away z t (near_seen f size eq.symm q.land.starts (test_interior on ?_) ?_ ?_ bad) loc
    · rw [Ten.in_I] at loc
      simp only [ite_true] at loc
      rw [abs_le] at close
      have : |z-Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)| ≤ 65*(j.s.B:ℤ) := by rw [abs_le]; omega
      omega
    · calc w < u+j.s.high := lo
        _ < t+4*j.s.high+j.s.high := add_lt_add_left l _
        _ = _ := by ring
    exact h.trans (add_le_add_left (hi.trans q.room.le) _)
  have long : j.A.M.P.upper < u := by
    change j.s.high < u
    rw [two_mul] at warm
    exact lt_of_add_lt_add_right (warm.trans_lt lo)
  exact ⟨⟨fun _ small => (long.not_ge small).elim,fun _ => g⟩,g⟩

/-- A live site over our unstruck end pitch passes its tests, from ten dwells before the stamp on. Until 140 dwells after
the strike it can only be our own pitch. -/
theorem mouth_seen (f : funded j.s) (eq : b = w+300000000000*j.s.high) (warm : 2*j.s.high ≤ w) {c : Bool}
    (clear : ¬e.scar (if c then 0 else j.s.Q-1)) (y₀ : Nineteen.place j.s e.y (if c then 0 else j.s.Q-1) ≤ y)
    (y₁ : y < Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)+j.s.B) (lo : b ≤ u+10*j.s.high)
    (hi : u ≤ v+60000000*j.s.high) (live : (atCell j.A ⟨y,u⟩).kind.live) : viewed j.A y u := by
  have size := q.core.size
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have oni : (if c then 0 else j.s.Q-1) < j.s.Q := by split <;> omega
  have wu : w ≤ u := by
    refine le_of_add_le_add_right (a:=10*j.s.high) (le_trans ?_ lo)
    rw [eq]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  obtain ⟨E,hE⟩ : ∃ E, E = Nineteen.place j.s e.y (if c then 0 else j.s.Q-1) := ⟨_,rfl⟩
  have ours (here : j.L.L.present (j.h E u)) : viewed j.A y u := by
    have same : y = E := by
      rcases (hE ▸ y₀ : E ≤ y).lt_or_eq with lt|same
      · have room : E+(j.s.B:ℤ) ≤ y := j.ok.1.1.legal u _ _ here (j.ground.letters _ live).1 lt
        rw [←hE] at y₁
        omega
      exact same.symm
    intro z zu uz
    refine q.site_test f eq warm (c:=c) (by rw [same,hE,sub_self,abs_zero]; positivity) ?_ (wu.trans_lt uz) (zu.trans hi)
    intro x s hit loc
    rw [same,hE] at loc
    exact clear ⟨x,s,hit,loc⟩
  rcases le_total u b with ub|bu
  · rcases q.land.choice with same|gone
    · have row := q.first.row u (ub.trans same.le) (by
        rw [←same]
        refine lo.trans (add_le_add_right ?_ _)
        unfold settleSpan settleDwells
        refine mul_le_mul_of_nonneg_right ?_ zero_le
        exact_mod_cast (show 10 ≤ min 900000000000 j.s.Q by omega))
      rw [hE] at ours
      exact ours (row.2.2 _ oni).1.1
    have wide : (5000:ℤ)*j.s.B ≤ (j.s.next.B:ℤ) := by
      rw [(limits j.s).1]
      exact_mod_cast Nat.mul_le_mul_right j.s.B (show 5000 ≤ j.s.Q by omega)
    have calm : Quiet j.s j.L j.h y w b := by
      refine near_quiet f size q.first q.hit eq.symm q.land.starts oni ?_
        (q.land.drySide.le.trans (le_self_add.trans q.room.le)) (.inr (.inl gone.le))
      have : |y-Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)| ≤ j.s.B := by rw [abs_le]; omega
      omega
    exact j.quiet_see calm warm wu ub
  rcases le_total u (v+140*j.s.high) with soon|late
  · have mem := q.no_loss oni clear bu soon
    have on' : (j.A.F (j.A.h E u)).kind.live := by
      rw [hE,show (j.A.F _).kind = .member from mem]; trivial
    exact ours (j.ground.letters _ on').1
  have area := near_area (by omega : 4000 ≤ j.s.Q) q.hit q.room
  refine area.viewAt (le_trans (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 20) zero_le) le_add_self) ?_
    ⟨(add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans late,hi⟩
  change y ∈ Set.Icc (e.y-40*(j.s.B:ℤ)) (e.y+((j.s.Q:ℤ)+40)*j.s.B)
  have full : 0 ≤ (j.s.Q:ℤ)*j.s.B := by positivity
  unfold Nineteen.place at y₀ y₁
  rw [Set.mem_Icc,add_mul]
  cases c
  · simp only [Bool.false_eq_true,ite_false] at y₀ y₁
    rw [Nat.cast_sub (by omega : 1 ≤ j.s.Q),Nat.cast_one,sub_mul,one_mul] at y₀ y₁
    omega
  simp only [ite_true,Nat.cast_zero,zero_mul,add_zero] at y₀ y₁
  omega

/-- The column of a site beyond the end, through the strike. -/
theorem rim_loose (f : funded j.s) (eq : b = w+300000000000*j.s.high) (warm : 2*j.s.high ≤ w) {c : Bool}
    (clear : ¬e.scar (if c then 0 else j.s.Q-1)) (apart : e.Apart c) (out : e.Beyond c 0 y)
    (close : |y-Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)| ≤ 50*(j.s.B:ℤ)) {A : Time} (lo : b ≤ A+10*j.s.high)
    (hi : t ≤ v+60000000*j.s.high) :
    Loose j.A y A t ∧ ∀ z ∈ Set.Icc A t, viewed j.A y z := by
  have size := q.core.size
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have up : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have wA : w ≤ A := by
    refine le_of_add_le_add_right (a:=10*j.s.high) (le_trans ?_ lo)
    rw [eq]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have see (x : ℤ) (out : e.Beyond c 0 x)
      (close : |x-Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)| ≤ 60*(j.s.B:ℤ)) (z : Time) (l : w < z+j.s.high)
      (h : z ≤ t) := q.site_test f eq warm (c:=c) close (apart.away out) l (h.trans hi)
  have step (d : Bool) : Gap15.near j.A y d = if d then y+j.s.B else y-j.s.B := rfl
  refine ⟨⟨j.ground,rfl,rfl,rfl,?_,?_,?_⟩,?_⟩
  · rw [two_mul] at warm
    exact (le_self_add.trans warm).trans wA
  · exact fun z h _ => see y out (close.trans (by omega)) z ((wA.trans_lt h.1).trans_le le_self_add) h.2
  · intro d u hu live
    have by₁ : |Gap15.near j.A y d-Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)| ≤ 60*(j.s.B:ℤ) := by
      rw [abs_le] at close ⊢
      rw [step]
      cases d <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> omega
    by_cases still : e.Beyond c 0 (Gap15.near j.A y d)
    · exact fun z zu uz => see _ still by₁ z ((wA.trans hu.1).trans_lt uz) (zu.trans hu.2)
    have low := lo.trans (add_le_add_left hu.1 _)
    refine q.mouth_seen f eq warm clear ?_ ?_ low (hu.2.trans hi) live <;>
    · rw [step] at still ⊢
      unfold Beyond at still out
      unfold Nineteen.place
      cases c <;> cases d <;> simp only [Bool.false_eq_true,ite_true,ite_false,zero_mul,add_zero,Nat.cast_zero] at still out ⊢ <;>
        (try rw [Nat.cast_sub (by omega : 1 ≤ j.s.Q),Nat.cast_one,sub_mul,one_mul]) <;> omega
  exact fun z hz x zx xz => see y out (close.trans (by omega)) x ((wA.trans hz.1).trans_lt xz) (zx.trans hz.2)

/-- A member of an overlapping colony beyond the end was born, after the stamp less ten dwells, from the neighbour toward
its own centre, if none stood there before the stamp. -/
theorem edge_step (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R) {c dir : Bool} {g : ℤ}
    (diff : e.y ≠ O) (on : n < j.s.Q)
    (near : |Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)-Nineteen.place j.s O n| < (j.s.B:ℤ))
    (clear : ¬e.scar (if c then 0 else j.s.Q-1)) (apart : e.Apart c) (site : y = O+g*j.s.B) (out : e.Beyond c 0 y)
    (close : |y-Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)| ≤ 50*(j.s.B:ℤ))
    (way : if dir then g+22 ≤ center j.s else center j.s+22 ≤ g)
    (none' : ∀ z, b ≤ z+10*j.s.high → z+3*j.s.high ≤ b → ¬belonging j.A O y z)
    (mem : belonging j.A O y t) (lo : b ≤ t+10*j.s.high) (hi : t ≤ v+60000000*j.s.high) :
    ∃ u, b ≤ u+10*j.s.high ∧ u+j.s.low/4 ≤ t ∧ belonging j.A O (Gap15.near j.A y dir) u := by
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
  obtain ⟨col,see⟩ := q.rim_loose f eq warm clear apart out close (A:=A) Ab.ge hi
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
  exact ⟨u,Ab.ge.trans (add_le_add_left birth.first.le _),birth.read.trans birth.latest,parent⟩

/-- `rim_none` for hits more than 4.1 pitches from the end. -/
theorem edge_none (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R) {c : Bool} (diff : e.y ≠ O)
    (on : n < j.s.Q) (base₀ : Nineteen.place j.s e.y (if c then 0 else j.s.Q-1) ≤ Nineteen.place j.s O n)
    (base₁ : Nineteen.place j.s O n < Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)+j.s.B)
    (edge : if c then (n:ℤ)+22 ≤ center j.s else center j.s+22 ≤ (n:ℤ))
    (clear : ¬e.scar (if c then 0 else j.s.Q-1)) (apart : e.Apart c) (last : T ≤ v+60000000*j.s.high)
    (close : ∀ u ∈ Set.Icc (v+140*j.s.high) T,
      (∀ w ∈ Set.Icc (v+22*j.s.high) u, ¬belonging j.A O (O+((n:ℤ)-((1:ℕ):ℤ)*sign c)*j.s.B) w) →
      ¬belonging j.A O (Nineteen.place j.s O n) u)
    (lo : b ≤ t+10*j.s.high) (hi : t ≤ T) (one : 1 ≤ m) (small : m ≤ 30) :
    ¬belonging j.A O (O+((n:ℤ)-(m:ℤ)*sign c)*j.s.B) t := by
  have size := q.core.size
  have scale : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have center₀ : center j.s = (j.s.Q:ℤ)/2 := rfl
  have low : 0 < j.s.low/4 := div_pos (limits j.s).2.2.1 (by norm_num)
  have oni : (if c then 0 else j.s.Q-1) < j.s.Q := by split <;> omega
  have near : |Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)-Nineteen.place j.s O n| < (j.s.B:ℤ) := by
    rw [abs_lt]; omega
  suffices all : ∀ N : ℕ, ∀ t, b ≤ t+10*j.s.high → t ≤ T → t < (N:Time)*(j.s.low/4) → ∀ m : ℕ, 1 ≤ m → m ≤ 30 →
      ¬belonging j.A O (O+((n:ℤ)-(m:ℤ)*sign c)*j.s.B) t by
    obtain ⟨N,hN⟩ := Archimedean.arch (t+j.s.low/4) low
    rw [nsmul_eq_mul] at hN
    exact all N t lo hi ((lt_add_of_pos_right _ low).trans_le hN) m one small
  intro N
  induction N with
  | zero => intro t _ _ h; simp at h
  | succ N ih =>
    intro t lo hi stamp m one small mem
    obtain ⟨m,rfl⟩ : ∃ m', m = m'+1 := ⟨m-1,by omega⟩
    have m₀ : 0 ≤ (m:ℤ)*j.s.B := by positivity
    have m₁ : (m:ℤ)*j.s.B ≤ 30*j.s.B := mul_le_mul_of_nonneg_right (by omega) scale.le
    have line : O+((n:ℤ)-((m+1:ℕ):ℤ)*sign c)*(j.s.B:ℤ) = Nineteen.place j.s O n-((m:ℤ)*j.s.B+j.s.B)*sign c := by
      unfold Nineteen.place; push_cast; ring
    have place : Nineteen.place j.s e.y (if c then 0 else j.s.Q-1) =
        if c then e.y else e.y+(j.s.Q:ℤ)*j.s.B-j.s.B := by
      unfold Nineteen.place
      cases c
      · simp only [Bool.false_eq_true,ite_false]
        rw [Nat.cast_sub (by omega : 1 ≤ j.s.Q),Nat.cast_one]; ring
      simp
    obtain ⟨u,ul,ut,par⟩ := q.edge_step f init big (dir:=c) diff on near clear apart rfl (by
        rw [line]
        rw [place] at base₀ base₁
        unfold Beyond
        cases c <;> simp only [sign,Bool.false_eq_true,ite_true,ite_false] at base₀ base₁ ⊢ <;> omega) (by
        rw [line,abs_le]
        cases c <;> simp only [sign,Bool.false_eq_true,ite_true,ite_false] at base₀ base₁ ⊢ <;> omega) (by
        cases c <;> simp only [sign,Bool.false_eq_true,ite_true,ite_false] at edge ⊢ <;> omega) (by
        intro z l h own
        refine q.past_inner f init big (c:=c) (m:=m+1) diff on near edge (by omega) own
          (l.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _))
          ?_
        rcases q.land.choice with same|gone
        · exact .inl (h.trans same.le)
        exact .inr ((add_le_add_left (le_self_add.trans h) _).trans gone.le)) mem lo (hi.trans last)
    have next : Gap15.near j.A (O+((n:ℤ)-((m+1:ℕ):ℤ)*sign c)*j.s.B) c = O+((n:ℤ)-(m:ℤ)*sign c)*j.s.B := by
      unfold Gap15.near
      change Ten.shift _ c j.s.B = _
      push_cast
      cases c <;> simp [Ten.shift,sign] <;> ring
    rw [next] at par
    have uT : u ≤ T := (le_self_add.trans ut).trans hi
    have before (w : Time) (wu : w ≤ u) : w < (N:Time)*(j.s.low/4) := by
      have h := ((add_le_add_left wu _).trans ut).trans_lt stamp
      rw [Nat.cast_succ,add_mul,one_mul] at h
      exact lt_of_add_lt_add_right h
    rcases Nat.eq_zero_or_pos m with zero|some'
    swap
    · exact ih u ul uT (before u le_rfl) m some' (by omega) par
    subst m
    have base : belonging j.A O (Nineteen.place j.s O n) u := by simpa [Nineteen.place] using par
    rcases le_total u b with ub|bu
    · exact q.end_apart f diff on near (ul.trans (add_le_add_right
        (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)) ub base
    rcases le_total u (v+140*j.s.high) with soon|late
    · exact q.rim_own f oni clear diff on near bu soon base
    refine close u ⟨late,uT⟩ (fun w hw => ih w ?_ (hw.2.trans uT) (before w hw.2) 1 le_rfl (by decide)) base
    exact (q.land.drySide.le.trans le_self_add).trans (hw.1.trans le_self_add)

/-- A colony with its centre 156 or more pitches outside our end has no member beyond that end either. -/
theorem edge_lee (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R) {c : Bool} (diff : e.y ≠ O)
    (on : n < j.s.Q) (near : |Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)-Nineteen.place j.s O n| < (j.s.B:ℤ))
    (far : if c then center j.s+156 ≤ (n:ℤ) else (n:ℤ)+156 ≤ center j.s)
    (clear : ¬e.scar (if c then 0 else j.s.Q-1)) (apart : e.Apart c) (out : e.Beyond c 0 y)
    (close : |y-Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)| ≤ 10*(j.s.B:ℤ)) (lo : b ≤ t+10*j.s.high)
    (hi : t ≤ v+60000000*j.s.high) : ¬belonging j.A O y t := by
  have size := q.core.size
  have scale : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have center₀ : center j.s = (j.s.Q:ℤ)/2 := rfl
  have place : Nineteen.place j.s e.y (if c then 0 else j.s.Q-1) =
      if c then e.y else e.y+(j.s.Q:ℤ)*j.s.B-j.s.B := by
    unfold Nineteen.place
    cases c
    · simp only [Bool.false_eq_true,ite_false]
      rw [Nat.cast_sub (by omega : 1 ≤ j.s.Q),Nat.cast_one]; ring
    simp
  have base : Nineteen.place j.s O n = O+(n:ℤ)*j.s.B := rfl
  have spot {y : ℤ} {u : Time} (out : e.Beyond c 0 y)
      (close : |y-Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)| ≤ 13*(j.s.B:ℤ)) (own : belonging j.A O y u) :
      ∃ m : ℕ, m ≤ 14 ∧ y = O+((n:ℤ)-(m:ℤ)*sign c)*j.s.B := by
    obtain ⟨g,eq⟩ := on_lattice own
    rw [place,base,abs_lt] at near
    rw [place,abs_le] at close
    unfold Beyond at out
    cases c <;> simp only [sign,Bool.false_eq_true,ite_true,ite_false,zero_mul,add_zero] at near close out ⊢
    · have a₀ : (n:ℤ) < g+1 := lt_of_mul_lt_mul_right (a:=(j.s.B:ℤ)) (by rw [add_mul]; omega) scale.le
      have a₁ : g < (n:ℤ)+15 := lt_of_mul_lt_mul_right (a:=(j.s.B:ℤ)) (by rw [add_mul]; omega) scale.le
      refine ⟨(g-(n:ℤ)).toNat,by omega,?_⟩
      rw [Int.toNat_of_nonneg (by omega),eq]; ring
    have a₀ : g < (n:ℤ)+1 := lt_of_mul_lt_mul_right (a:=(j.s.B:ℤ)) (by rw [add_mul]; omega) scale.le
    have a₁ : (n:ℤ) < g+15 := lt_of_mul_lt_mul_right (a:=(j.s.B:ℤ)) (by rw [add_mul]; omega) scale.le
    refine ⟨((n:ℤ)-g).toNat,by omega,?_⟩
    rw [Int.toNat_of_nonneg (by omega),eq]; ring
  have deep (y : ℤ) (u : Time) (out : e.Beyond c 2 y)
      (close : |y-Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)| ≤ 13*(j.s.B:ℤ)) (l : b ≤ u+10*j.s.high)
      (h : u ≤ v+60000000*j.s.high) : ¬belonging j.A O y u := by
    intro own
    have out₀ : e.Beyond c 0 y := by
      unfold Beyond at out ⊢
      cases c <;> simp only [Bool.false_eq_true,ite_true,ite_false] at out ⊢ <;> omega
    obtain ⟨m,m₀,eq⟩ := spot out₀ close own
    rw [eq] at own
    refine q.outer_early_near f init big (c:=c) diff on near (m:=m) (by omega) (by
      cases c <;> simp only [Bool.false_eq_true,ite_true,ite_false] at far ⊢ <;> omega) own l h ?_
    intro z s hit
    have away := apart z s hit
    rw [←eq]
    unfold Beyond at out
    cases c <;> simp only [sign,Bool.false_eq_true,ite_true,ite_false] at away out ⊢ <;> omega
  have descend (r : ℤ) (r₀ : 0 ≤ r) (r₁ : r ≤ 1) (more : ∀ y u, e.Beyond c (r+1) y →
      |y-Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)| ≤ (11+r)*(j.s.B:ℤ) → b ≤ u+10*j.s.high →
      u ≤ v+60000000*j.s.high → ¬belonging j.A O y u) (y : ℤ) (u : Time) (out : e.Beyond c r y)
      (close : |y-Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)| ≤ (10+r)*(j.s.B:ℤ)) (l : b ≤ u+10*j.s.high)
      (h : u ≤ v+60000000*j.s.high) : ¬belonging j.A O y u := by
    intro own
    have r₂ : 0 ≤ r*(j.s.B:ℤ) := mul_nonneg r₀ scale.le
    have r₃ : r*(j.s.B:ℤ) ≤ 1*j.s.B := mul_le_mul_of_nonneg_right r₁ scale.le
    rw [add_mul] at close
    simp only [Beyond,add_mul] at more
    have out₀ : e.Beyond c 0 y := by
      unfold Beyond at out ⊢
      cases c <;> simp only [Bool.false_eq_true,ite_true,ite_false,zero_mul,add_zero] at out ⊢ <;> omega
    obtain ⟨m,m₀,eq⟩ := spot out₀ (by omega) own
    obtain ⟨z,zl,zu,par⟩ := q.edge_step f init big (dir:=!c) diff on near clear apart eq out₀ (by omega) (by
        cases c <;> simp only [sign,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at far ⊢ <;> omega)
      (by
        intro z l h own
        rw [eq] at own
        obtain ⟨w₀,_,eq₀,_⟩ := q.near_absent f init big diff near
        obtain ⟨g,hg⟩ := exists_add_of_le (show 10000000000*j.s.high ≤ z from by
          refine le_of_add_le_add_right (a:=10*j.s.high) (le_trans ?_ l)
          rw [eq₀,←add_mul]
          exact (mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans le_add_self)
        rw [add_comm] at hg
        refine q.past_outer_near f init big (c:=c) (m:=m) diff on near (by
            cases c <;> simp only [Bool.false_eq_true,ite_true,ite_false] at far ⊢ <;> omega) (by omega) hg.symm
          (l.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)) ?_ own
        rcases q.land.choice with same|gone
        · exact .inl (h.trans same.le)
        exact .inr ((add_le_add_left (le_self_add.trans h) _).trans gone.le)) own l h
    have step : Gap15.near j.A y (!c) = if (!c) then y+j.s.B else y-j.s.B := rfl
    refine more _ z ?_ ?_ zl ((le_self_add.trans zu).trans h) par
    · rw [step]
      unfold Beyond at out
      cases c <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at out ⊢ <;> omega
    rw [step]
    rw [abs_le] at close ⊢
    cases c <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at close ⊢ <;> omega
  refine descend 0 le_rfl (by decide) ?_ y t out (close.trans (by omega)) lo hi
  intro y u out close
  refine descend 1 (by decide) le_rfl ?_ y u (by simpa using out) (close.trans (by omega))
  exact fun y u out close => deep y u (by simpa using out) (close.trans (by omega))
end Urgent
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.edge_none
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.edge_lee
