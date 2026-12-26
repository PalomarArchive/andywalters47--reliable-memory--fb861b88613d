module

public import Mine.EndStretch
public import Gacs.Paper.S17.Relight.SlowMark
public import Gacs.Paper.S17.Relight.SpreadSeed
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

@[expose] public section

/- A quiet pair cannot avoid a genuine contact over a full marking cycle.
   The test at the inward seat is asymmetric because a refill takes its
   instruction from the direction of the centre. -/
namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gap15
open Stage Stage.RecoveryWindow Stage.Chain
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow}
  {a T v b u : Time} {k i n : ℕ}

def seated (e : j.RecoveryWindow) (m : ℕ) (t : Time) := member j.A (Seventeen.baseAt j.A e.y m) t

theorem full_turn (q : e.Urgent i v a b) (f : funded j.s) (on : k+1 < j.s.Q)
    (lo : v+51192*j.s.high ≤ u) (length : u+3200341*j.s.high ≤ T)
    (last : T ≤ v+60000000*j.s.high)
    (left : ∀ t ∈ Set.Icc u T, seated e k t)
    (right : ∀ t ∈ Set.Icc u T, seated e (k+1) t)
    (seat : (plate j e.y T k).addr.val = (k:ℤ)) : joint j.A e.y T k := by
  have test := end_watch q.hit q.room last
  have low : v+23*j.s.high ≤ u :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans lo
  have uT : u ≤ T := le_self_add.trans length
  have run (m : ℕ) (hm : m < j.s.Q) (kept : ∀ z ∈ Set.Icc u T, seated e m z) :
      MemberRun j.A (Seventeen.baseAt j.A e.y m) u T :=
    ⟨j.ground,uT,kept,fun y h => test.checks m hm y ⟨low.trans h.1,h.2⟩⟩
  have here := run k (by omega) left
  have there := run _ on right
  have stop : u+41*j.s.high+3200300*j.s.high ≤ T := by rw [add_assoc,←add_mul]; norm_num; exact length
  obtain ⟨t,h,meet⟩ := Slow.contact_in (dir:=true) (later_tests (test k (by omega)) low)
    here le_self_add stop (fun w date => by
      have date' : w ∈ Set.Icc u T := ⟨le_self_add.trans date.1,date.2.trans stop⟩
      have seed : Spread.here j e.y k w := by
        refine ⟨left w date',?_⟩
        change (j.markAt (Seventeen.baseAt j.A e.y k) w).addr.val = _
        rw [j.stored f here date'.1 date'.2, ←j.stored f here uT le_rfl]
        exact seat
      exact seed.facing (by omega) on)
  rw [←forward_site] at there
  have joint₁ := Lasting.permanent f here there h.1 (h.2.trans stop) meet
  unfold Stage.contact at joint₁
  rw [forward_site] at joint₁
  exact joint₁

def since (j : Stage p d) (v T : Time) :=
  max (v+51192*j.s.high) (T-3200341*j.s.high)

/-- Time of the inward absence may be chosen arbitrarily close to the
last such absence. An outer absence cannot finish strictly later. -/
def recentIn (e : j.RecoveryWindow) (v T : Time) (inside outside : ℕ) : Prop :=
  (∃ w ∈ Set.Icc (since j v T) T, ¬seated e inside w) ∧
  ∀ w ∈ Set.Icc (v+51192*j.s.high) T, ¬seated e outside w →
    ∃ z ∈ Set.Icc w T, ¬seated e inside z

/-- The latest refill of the inside seat. The outside was occupied at
the refill and has been occupied ever since. Both still stand at T. -/
def returnedIn (e : j.RecoveryWindow) (v T : Time) (inside outside : ℕ) (side : Bool) :=
  recentIn e v T inside outside ∧ ∃ u z, since j v T < z ∧
    Restored j.A (Seventeen.baseAt j.A e.y inside) side u z T ∧
    ∀ w ∈ Set.Icc z T, seated e outside w

theorem recentIn.returned (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) {m o : ℕ} {side : Bool} (h : recentIn e v T m o)
    (on : m < j.s.Q) (far : if side then (m:ℤ) ≤ center j.s-delta else center j.s+delta ≤ (m:ℤ))
    (last : T ≤ v+60000000*j.s.high) (now : seated e m T)
    (pos : (plate j e.y T m).addr.val = (m:ℤ)) : returnedIn e v T m o side := by
  have low : v+23*j.s.high ≤ since j v T :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans (le_max_left _ _)
  have after : v+51190*j.s.high ≤ since j v T :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans (le_max_left _ _)
  have test := later_tests (end_watch q.hit q.room last m on) low
  obtain ⟨u,z,dir,cz,born⟩ := restoration j.ground (j.protocol f).table test
    (fun w lo hi other live => (Nat.le_add_right _ _).trans_lt
      (q.after_clearance f init big on ⟨after.trans lo,hi.trans last⟩ other live)) le_rfl now h.1
  have order := exterior_order f born ⟨j.ground,born.ordered,born.held,
      fun y hy => test.check (.inl rfl) (cz.le.trans hy.1) hy.2⟩ pos
  have eq : dir = side := by
    cases dir <;> cases side <;> simp only [ite_true,Bool.false_eq_true,ite_false] at far order <;>
      first | rfl | omega
  subst dir
  refine ⟨h,u,z,cz,born,?_⟩
  intro w date
  by_contra loss
  obtain ⟨y,hy,bad⟩ := h.2 w ⟨(le_max_left _ _).trans (cz.le.trans date.1),date.2⟩ loss
  exact bad (born.held _ ⟨date.1.trans hy.1,hy.2⟩)


def freshSplit (e : j.RecoveryWindow) (v T : Time) (n k : ℕ) : Prop :=
  (n < 59 ∧ ∀ w ∈ Set.Icc (v+51192*j.s.high) T, seated e k w ∧ seated e (k+1) w) ∨
  (k ≤ 40 ∧ returnedIn e v T (k+1) k true) ∨
  (j.s.Q ≤ k+42 ∧ returnedIn e v T k (k+1) false)

def FreshEnds : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r → nearTipL e → ¬e.lit v →
      ∀ r' : Rims j.s, e.nearClear r' → (r'.L ≤ 1 ∨ j.s.Q ≤ r'.R+1) →
      ∀ n < 1000, e.NearHeld r' a (slot j v n) →
      ∀ k, 21 ≤ k → k+23 ≤ j.s.Q → r'.L ≤ k+1 → k < r'.R →
      (∀ t ∈ Set.Icc (purged j.A (slot j v n)+349*j.s.high) (j.warmEnd (slot j v n) r'),
        ∀ m, m+1 < j.s.Q → m ≠ k → joint j.A e.y t m) →
      (∀ t ∈ Set.Icc (purged j.A (slot j v n)+41*j.s.high) (j.observeAt (slot j v n) r'),
        ¬joint j.A e.y t k) →
      stretched e a (j.warmEnd (slot j v n) r') k →
      freshSplit e v (purged j.A (slot j v n)+41*j.s.high) n k →
      (∃ s, purged j.A (slot j v n)+349*j.s.high ≤ s ∧
        s+3590*j.s.high ≤ j.observeAt (slot j v n) r' ∧ EndClock j e.y r' k s) ∨
      Sewn e r' a v k (purged j.A (slot j v n)+41*j.s.high) ∨
      ∃ r₀ : Rims j.s, e.nearClear r₀ ∧ 2 ≤ r₀.L ∧ r₀.R+2 ≤ j.s.Q ∧ r₀.L ≤ k+1 ∧ k < r₀.R ∧
        e.planted r₀ a (j.warmEnd (slot j v n) r₀)



theorem stretched_of_fresh (work : FreshEnds) : StretchedEnds := by
  intro g j init e req i v a b r rem tip dark r' cover edge n idx held k lo hi kl kr row cut stretch
  have q := rem.toUrgent
  have f := Stage.paid (Assembly.receiver.room g) j
  let T := purged j.A (slot j v n)+41*j.s.high
  let c := v+51192*j.s.high
  have big := q.core.size
  have shape := end_shape r' (by omega) edge lo hi kl kr
  have len : 1 ≤ r'.length := by unfold Rims.length; omega
  have last := (near_dates (j:=j) (r:=r') v idx).2
  have early : T ≤ purged j.A (slot j v n)+349*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have within : T ≤ j.observeAt (slot j v n) r' :=
    early.trans (le_self_add.trans (near_split (j:=j) (u:=slot j v n) len))
  have clip : j.observeAt (slot j v n) r' ≤ j.warmEnd (slot j v n) r' := by rw [←observe_end]; exact le_self_add
  have t₀ : T = v+51231*j.s.high+(n:Time)*(54475*j.s.high) := by
    change slot j v n+5700*j.s.high+41*j.s.high = _
    unfold Stage.RecoveryWindow.slot
    ring
  have cT : c ≤ T := by rw [t₀]; exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans le_self_add
  have after (n₀ : 59 ≤ n) : c+3200341*j.s.high ≤ T := by
    rw [t₀]
    have steps : (59:Time) ≤ n := by exact_mod_cast n₀
    have low := mul_le_mul_of_nonneg_right steps (zero_le : 0 ≤ 54475*j.s.high)
    refine le_trans ?_ (add_le_add_right low (v+51231*j.s.high))
    dsimp [c]
    rw [add_assoc,←add_mul,add_assoc,←mul_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have seat := (held.placed ⟨le_self_add,within.trans clip⟩ (show k < j.s.Q by omega)).2
  by_cases joined : Sewn e r' a v k T
  · exact .inr (.inl joined)
  apply work g j init e req rem tip dark r' cover edge n idx held k lo hi kl kr row cut stretch
  have force (both : ∀ w ∈ Set.Icc (since j v T) T, seated e k w ∧ seated e (k+1) w) :
      freshSplit e v T n k := by
    have small : c+3200341*j.s.high > T := by
      by_contra! enough
      have paid : since j v T+3200341*j.s.high ≤ T := by
        by_cases h : T-3200341*j.s.high ≤ c
        · rw [show since j v T = c from max_eq_left h]; exact enough
        have base : 3200341*j.s.high ≤ T := le_add_self.trans enough
        rw [show since j v T = T-3200341*j.s.high from max_eq_right (le_of_not_ge h)]
        exact (tsub_add_cancel_of_le base).le
      exact cut T ⟨le_rfl,within⟩ (full_turn q f (by omega) (le_max_left _ _) paid ((within.trans clip).trans last)
        (fun w hw => (both w hw).1) (fun w hw => (both w hw).2) seat)
    have eq : since j v T = c := max_eq_left (tsub_le_iff_right.mpr small.le)
    rw [eq] at both
    exact .inl ⟨lt_of_not_ge (fun n₀ => small.not_ge (after n₀)),both⟩
  have rule (l h : ℕ) (asked : ∀ w ∈ Set.Icc c T, ¬seated e l w →
      (∀ y ∈ Set.Icc w T, seated e h y) → Sewn e r' a v k T) :
      recentIn e v T h l ∨ (∀ w ∈ Set.Icc (since j v T) T, seated e l w ∧ seated e h w) := by
    have after₀ (w) (date : w ∈ Set.Icc c T) (bad : ¬seated e l w) :
        ∃ z ∈ Set.Icc w T, ¬seated e h z := by
      by_contra! keep
      exact joined (asked w date bad keep)
    by_cases gone : ∃ w ∈ Set.Icc (since j v T) T, ¬seated e h w
    · exact .inl ⟨gone,after₀⟩
    push Not at gone
    right
    intro w date
    refine ⟨?_,gone w date⟩
    by_contra bad
    obtain ⟨z,hit,no⟩ := after₀ w ⟨(le_max_left _ _).trans date.1,date.2⟩ bad
    exact no (gone _ ⟨date.1.trans hit.1,hit.2⟩)
  have main := le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)
  have cen : center j.s = (j.s.Q:ℤ)/2 := rfl
  have bound := (within.trans clip).trans last
  have newIn (m o : ℕ) (on : m < j.s.Q) (hit : recentIn e v T m o) : r'.L ≤ m ∧ m < r'.R := by
    by_contra! outside
    obtain ⟨w,date,bad⟩ := hit.1
    have sinceA : a ≤ since j v T :=
      le_self_add.trans (q.land.near.le.trans (q.land.drySide.le.trans (le_self_add.trans (le_max_left _ _))))
    exact bad (held.outside m ⟨on,by omega⟩ w ⟨sinceA.trans date.1,date.2.trans (within.trans clip)⟩).1
  rcases edge with l|h
  · rcases rule k (k+1) (fun w date bad keep => .absentL w l date.1 date.2 bad keep) with hit|both
    · have := newIn (k+1) k (by omega) hit
      have seat₁ := held.placed ⟨le_self_add,within.trans clip⟩ (show k+1 < j.s.Q by omega)
      exact .inr (.inl ⟨by omega,recentIn.returned (side:=true) q f init main hit
        (by omega) (by simp only [ite_true]; unfold delta; omega) bound seat₁.1 seat₁.2⟩)
    exact force both
  rcases rule (k+1) k (fun w date bad keep => .absentR w h date.1 date.2 bad keep) with hit|both
  · have := newIn k (k+1) (by omega) hit
    have seat₀ := held.placed ⟨le_self_add,within.trans clip⟩ (show k < j.s.Q by omega)
    exact .inr (.inr ⟨by omega,recentIn.returned (side:=false) q f init main hit
      (by omega) (by simp only [Bool.false_eq_true,ite_false]; unfold delta; omega) bound seat₀.1 seat₀.2⟩)
  exact force (fun w date => (both w date).symm)

theorem near_end_from_fresh (work : FreshEnds) : NearEndSeams :=
  near_end_from_stretched (stretched_of_fresh work)

#print axioms near_end_from_fresh

