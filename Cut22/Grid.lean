module

public import Cut22.Lives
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

/-! Calls on the grid of a window. A member which has not announced its death lives on for more than 41 upper dwells, and a
claim seen twice within two upper dwells was there all the time. -/

@[expose] public section

namespace Gacs.Paper.Contested
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n m u w u' w' : ℕ} {t v : Time}

/-- A call with its read and its commit on the grid. -/
structure Call (j : Stage p d) (z : ℤ) (a : ℕ) (k : ℤ) (u w : ℕ) : Prop where
  sw : switch j.A.h (pt j z k) (date a w)
  real : ∃ t, PhysicalRead j.A (pt j z k) t (date a w) ∧ t+j.A.M.P.lower/4 ≤ date a w ∧ ⌊t⌋₊ = a+u

namespace Call
variable (c : Call j z a k u w)
include c

theorem spread : u+lagN j.s ≤ w ∧ w ≤ u+highN j.s ∧
    (∀ m, u ≤ m → m < w → j.A.h (pt j z k) (date a m) = j.A.h (pt j z k) (date a u)) ∧
    ∀ m, u < m → m < w → ¬switch j.A.h (pt j z k) (date a m) := by
  obtain ⟨t,r,lag,e⟩ := c.real
  obtain ⟨_,x,y,s,q⟩ := PhysicalRead.floor r lag
  rw [e] at x y s q
  exact ⟨by omega,by omega,fun m l h => s _ (by omega) (by omega),fun m l h => q _ (by omega) (by omega)⟩

theorem made : Gap15.producedAt j.A (pt j z k) (date a u) (date a w) := by
  obtain ⟨t,r,lag,e⟩ := c.real
  have := (PhysicalRead.floor r lag).1
  rwa [e] at this

/-- The real read sees the same row. -/
theorem read : ∃ t, PhysicalRead j.A (pt j z k) t (date a w) ∧ atTime j.A.h t = atTime j.A.h (date a u) := by
  obtain ⟨t,r,_,e⟩ := c.real
  refine ⟨t,r,funext fun y => ?_⟩
  have := floor_state (j := j) y t
  rw [e] at this
  exact this

theorem lt : u < w := by have := c.spread.1; have := lag_pos j.s; omega

end Call

namespace Window
variable {anchor : ℤ} (W : Window j z a N anchor)
include W

/-- A switch which starts or ends a member is a call. -/
theorem call_of (zone : anchor-310 ≤ k ∧ k ≤ anchor+310) (k0 : -2 ≤ k) (kQ : k ≤ j.s.Q+1) (late : highN j.s ≤ n+1) (nN : n+1 ≤ N)
    (sw : switch j.A.h (pt j z k) (date a (n+1)))
    (live : member j.A (pt j z k) (date a n) ∨ member j.A (pt j z k) (date a (n+1))) : ∃ u, Call j z a k u (n+1) := by
  obtain ⟨t,r,lag⟩ := read_of W (by omega) k0 kQ nN sw live
  have := (PhysicalRead.floor r lag).2.2.1
  exact ⟨⌊t⌋₊-a,sw,t,r,lag,by omega⟩

/-- The call which wrote the present state of a member. -/
theorem last_call (zone : anchor-310 ≤ k ∧ k ≤ anchor+310) (k0 : -2 ≤ k) (kQ : k ≤ j.s.Q+1) (late : 2*highN j.s ≤ n) (nN : n ≤ N)
    (on : member j.A (pt j z k) (date a n)) :
    ∃ u w, Call j z a k u w ∧ w ≤ n ∧ n < w+highN j.s ∧
      ∀ m, w ≤ m → m ≤ n → j.A.h (pt j z k) (date a m) = j.A.h (pt j z k) (date a w) := by
  have live : (j.A.F (j.A.h (pt j z k) (date a n))).kind.live := by
    rw [show (j.A.F _).kind = .member from on]; trivial
  have big : j.A.M.P.upper ≤ date a n := by
    change ((highN j.s:ℕ):Time) ≤ ((a+n:ℕ):Time)
    exact_mod_cast (by omega : highN j.s ≤ a+n)
  obtain ⟨b,bn,lim,sb⟩ := recent_live j.ground (W.sees (by omega) k0 kQ (date_le.mpr (Nat.zero_le _)) (date_le.mpr nN)) live big
  obtain ⟨v,vn,sv,same,last⟩ := latest j.ground.regular.right j.ground.regular.finite (pt j z k) (date a n)
  have bv := last b bn sb
  obtain ⟨q,rfl⟩ := switches_integer j.gridline sv
  have q1 : q ≤ a+n := by unfold date at vn; exact_mod_cast vn
  have q2 : a+n < q+highN j.s := by
    have : ((a+n:ℕ):Time) < ((q+highN j.s:ℕ):Time) := by
      rw [Nat.cast_add q]
      exact lim.trans_le (add_le_add_left bv _)
    exact_mod_cast this
  obtain ⟨w,rfl⟩ : ∃ w, q = a+(w+1) := ⟨q-a-1,by have := lag_pos j.s; have := lag_high j.s; omega⟩
  have stay (m : ℕ) (l : w+1 ≤ m) (h : m ≤ n) :
      j.A.h (pt j z k) (date a m) = j.A.h (pt j z k) (date a (w+1)) := by
    by_contra ne
    obtain ⟨x,x1,x2,sx⟩ := change_between j.ground.regular.right (date_le.mpr l) ne
    exact x1.not_ge (last x (x2.trans (date_le.mpr h)) sx)
  obtain ⟨u,c⟩ := W.call_of (by omega) k0 kQ (n := w) (by omega) (by omega) sv
    (.inr (by unfold member at on ⊢; rwa [←stay n (by omega) le_rfl]))
  exact ⟨u,w+1,c,by omega,by omega,stay⟩

/-- Two switches around the life of a member are a lower dwell apart. -/
theorem apart (zone : anchor-310 ≤ k ∧ k ≤ anchor+310) (k0 : -2 ≤ k) (kQ : k ≤ j.s.Q+1) (c : Call j z a k u w) (c' : Call j z a k u' w') (lt : w < w')
    (w'N : w' ≤ N) (live : member j.A (pt j z k) (date a u') ∨ member j.A (pt j z k) (date a w')) :
    w ≤ u' ∧ w+lowN j.s ≤ w' := by
  obtain ⟨_,_,held,quiet⟩ := c'.spread
  refine ⟨le_of_not_gt fun h => quiet w h lt c.sw,?_⟩
  obtain ⟨n,rfl⟩ : ∃ n, w' = n+1 := ⟨w'-1,by omega⟩
  have g := j.ground
  have pos : (0:Time) < date a (n+1) := by unfold date; exact_mod_cast Nat.succ_pos _
  obtain ⟨v,start,next,last⟩ := prior g.regular.finite pos c'.sw
  have test := W.tests k (by rw [abs_le]; omega) k0 kQ (date a (n+1)) ((date_le.mpr (Nat.zero_le _)).trans le_self_add) (date_le.mpr w'N)
  have un := c'.lt
  have wv := last _ (date_lt.mpr lt) c.sw
  have old : j.A.M.L.present (j.A.h (pt j z k) v) := by
    rcases live with h|h
    · have vn : v ≤ date a n := by
        obtain ⟨m,rfl⟩ := switches_integer j.gridline start
        have := next.1
        unfold date at this ⊢
        rw [Nat.cast_lt] at this
        rw [Nat.cast_le]
        omega
      have l : (j.A.F (j.A.h (pt j z k) (date a n))).kind.live := by
        rw [held n (by omega) (by omega),show (j.A.F _).kind = .member from h]; trivial
      rw [throughout g.regular.right next vn (date_lt.mpr (Nat.lt_succ_self n))] at l
      exact (g.letters _ l).1
    · have y : (atCell j.A ⟨pt j z k,date a (n+1)⟩).kind.live := by
        rw [show (atCell j.A ⟨pt j z k,date a (n+1)⟩).kind = .member from h]; trivial
      rcases Fifteen.prior_live j.A g test.1 y with ⟨q,_⟩|⟨r,hr,r₀⟩
      · exact (pos.ne' q).elim
      have pred₀ : leftValue j.A.h (pt j z k) (date a (n+1)) (j.A.h (pt j z k) v) :=
        ⟨v,next.1,fun _ l₀ d₀ => throughout g.regular.right next l₀.le d₀⟩
      rwa [left_unique pred₀ hr]
  have low := lower g.tests start next old (own_guard _ test.2)
  have : date a w+((lowN j.s:ℕ):Time) ≤ date a (n+1) := (add_le_add_left wv _).trans low
  unfold date at this
  have : a+w+lowN j.s ≤ a+(n+1) := by exact_mod_cast this
  omega

/-- A claim which has not announced its death stays for more than 41 upper dwells. -/
theorem lives (zone : anchor-308 ≤ k ∧ k ≤ anchor+308) (k0 : 0 ≤ k) (kQ : k < j.s.Q) (mn : m ≤ n) (soon : n ≤ m+41*highN j.s) (nN : n ≤ N)
    (c : claim j z k (date a m)) (calm : (j.A.F (j.A.h (pt j z k) (date a m))).dying.self = false) :
    claim j z k (date a n) := by
  suffices all : ∀ i, m ≤ i → i ≤ n → ∀ q, m ≤ q → q ≤ i → claim j z k (date a q) from all n mn le_rfl n mn le_rfl
  intro i mi
  induction i, mi using Nat.le_induction with
  | base => exact fun _ q l h => by rwa [le_antisymm h l]
  | succ i mi ih =>
    intro h
    have past := ih (by omega)
    suffices new : member j.A (pt j z k) (date a (i+1)) by
      have run := W.run (by omega) (k := k) (m := m) (n := i+1) (by omega) (by omega) (by omega) (by omega) (fun q l e => by
        rcases Nat.lt_or_ge i q with r|r
        · rwa [show q = i+1 by omega]
        · exact (past q l r).1)
      have e := j.stored W.fund run (date_le.mpr (by omega : m ≤ i+1)) le_rfl
      intro q l e'
      rcases Nat.lt_or_ge i q with r|r
      · rw [show q = i+1 by omega]
        exact ⟨new,by rw [e]; exact c.2⟩
      · exact past q l r
    by_contra gone
    have sw := next_date (j := j) (z := z) (k := k) (a := a) (n := i) (fun e => gone (by
      unfold member; rw [e]; exact (past i mi le_rfl).1))
    have lt : date a m < date a (i+1) := date_lt.mpr (by omega)
    have old : ∀ v ∈ Set.Ico (date a m) (date a (i+1)), claim j z k v := by
      intro v hv
      obtain ⟨q,l,_,b,s⟩ := grid_of (j := j) hv.1 hv.2.le
      have : q ≤ i := by have := date_lt.mp (b.trans_lt hv.2); omega
      have := past q l this
      unfold claim member Stage.markAt at this ⊢
      rwa [s]
    obtain ⟨t,r,mt⟩ := outgoing lt (W.guards (by omega) (by omega) (by omega) (date_le.mpr (Nat.zero_le _)) (date_le.mpr (by omega)))
      sw fun v hv => (old v hv).1
    have sd : max (date a m) t < date a (i+1) := max_lt lt r.before
    have same := r.held _ (le_max_right (date a m) t) sd
    have here := old _ ⟨le_max_left _ _,sd⟩
    rcases departure (j.physical (atTime j.h t) (pt j z k) _ r.called) mt gone with ⟨e,doom⟩|⟨on,due,_⟩
    · have mid : k = center j.s := by
        have at' := e.near mt doom
        have num := here.2
        unfold Stage.markAt at num
        rw [same] at num
        have site : Control.midway j.s k := by rw [←num]; exact at'
        have core := W.core
        unfold Control.midway at site
        omega
      subst mid
      have back : claim j z (center j.s) t := by
        have c := here
        unfold claim member Stage.markAt at c ⊢
        rwa [same] at c
      exact W.early t _ (date_le.mpr (Nat.zero_le _)) (date_le.mpr (by omega)) r.before r.short.le r.called ⟨back,e,doom⟩
    · have one : j.dieLeft (pt j z k) t = 1 := final_bill (j := j) (x := pt j z k) (u := t) on due
      have one' : j.dieLeft (pt j z k) (max (date a m) t) = 1 := by
        rw [←one]; unfold dieLeft; rw [same]
      have run : MemberRun j.A (pt j z k) (date a m) (max (date a m) t) :=
        ⟨j.ground,le_max_left _ _,fun v hv => (old v ⟨hv.1,hv.2.trans_lt sd⟩).1,
          fun v hv => W.guards (by omega) (by omega) (by omega) ((date_le.mpr (Nat.zero_le _)).trans hv.1)
            ((hv.2.trans sd.le).trans (date_le.mpr (by omega)))⟩
      have credit := j.depth_credit run (sd.trans_le (by
        change _ ≤ date a m+42*((highN j.s:ℕ):Time)
        unfold date
        exact_mod_cast (by omega : a+(i+1) ≤ a+m+42*highN j.s)))
      have := j.no_announcement (x := pt j z k) (a := date a m) calm
      omega

/-- A site was dark for two upper dwells before a new claim, so a claim seen twice in this time never went away. -/
theorem steady (zone : anchor-308 ≤ k ∧ k ≤ anchor+308) (k0 : 0 ≤ k) (kQ : k < j.s.Q) (soon : n < m+2*highN j.s) (nN : n ≤ N)
    (l : member j.A (pt j z k) (date a m)) (r : claim j z k (date a n)) {i : ℕ} (mi : m ≤ i) (iN : i ≤ n) :
    claim j z k (date a i) := by
  obtain ⟨m',mn',all,s⟩ := W.life (by omega) (by omega) (by omega) nN r
  by_cases e : m' ≤ m
  · exact all i (e.trans mi) iN
  exfalso
  rcases s with s|⟨m'',rfl,no⟩
  · omega
  obtain ⟨t,dir,g,_,_⟩ := W.grant (by omega) k0 kQ (by omega) no (all _ le_rfl mn')
  have fresh := j.fresh_run W.fund (W.front (by omega) k0 kQ) (date_lt.mpr (Nat.succ_pos _)) (date_le.mpr (by omega)) g
  refine fresh.dim (date a m) ?_ (date_lt.mpr (by omega)) ?_
  · change _ < date a m+2*((highN j.s:ℕ):Time)
    unfold date
    exact_mod_cast (by omega : a+(m''+1) < a+m+2*highN j.s)
  · refine j.ground.letters _ ?_
    rw [show (j.A.F _).kind = .member from l]; trivial

end Window
end
end Gacs.Paper.Contested
