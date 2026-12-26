module

public import Cut22.Window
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

/-! Every claim of a window goes back without a break to the first date or to a real grant inside the window. So a contact
between two claims lasts as long as both do. -/

@[expose] public section

namespace Gacs.Paper.Contested
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n m : ℕ} {t v : Time}

/-- The grid date below a real date of the window. -/
theorem grid_of (l : date a m ≤ t) (h : t ≤ date a n) :
    ∃ i, m ≤ i ∧ i ≤ n ∧ date a i ≤ t ∧ ∀ x, j.A.h x t = j.A.h x (date a i) := by
  have l' : a+m ≤ ⌊t⌋₊ := Nat.le_floor l
  have h' : ⌊t⌋₊ ≤ a+n := by
    have := Nat.floor_mono h
    unfold date at this
    rwa [Nat.floor_natCast] at this
  refine ⟨⌊t⌋₊-a,by omega,by omega,?_,fun x => ?_⟩
  · unfold date
    rw [Nat.add_sub_cancel' (by omega)]
    exact Nat.floor_le zero_le
  · unfold date
    rw [Nat.add_sub_cancel' (by omega)]
    exact floor_state x t

namespace Window
variable {anchor : ℤ} (W : Window j z a N anchor)
include W

theorem guards (zone : anchor-310 ≤ k ∧ k ≤ anchor+310) (k0 : -2 ≤ k) (kQ : k ≤ j.s.Q+1) (l : date a 0 ≤ t) (h : t ≤ date a N) :
    guard j.A.M j.A.h (pt j z k) t true := (W.tests k (by rw [abs_le]; omega) k0 kQ t (l.trans le_self_add) h).2

theorem sees (zone : anchor-310 ≤ k ∧ k ≤ anchor+310) (k0 : -2 ≤ k) (kQ : k ≤ j.s.Q+1) (l : date a 0 ≤ t) (h : t ≤ date a N) : viewed j.A (pt j z k) t := by
  intro v e f
  refine W.tests k (by rw [abs_le]; omega) k0 kQ v (l.trans (f.le.trans ?_)) (e.trans h)
  exact add_le_add_right (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 4)) _

theorem run (zone : anchor-310 ≤ k ∧ k ≤ anchor+310) (k0 : -2 ≤ k) (kQ : k ≤ j.s.Q+1) (mn : m ≤ n) (nN : n ≤ N)
    (all : ∀ i, m ≤ i → i ≤ n → member j.A (pt j z k) (date a i)) :
    MemberRun j.A (pt j z k) (date a m) (date a n) := by
  refine ⟨j.ground,date_le.mpr mn,fun t h => ?_,fun t h => W.guards (by omega) k0 kQ
    ((date_le.mpr (Nat.zero_le _)).trans h.1) (h.2.trans (date_le.mpr nN))⟩
  obtain ⟨i,l,e,_,s⟩ := grid_of (j := j) h.1 h.2
  unfold member
  rw [s]
  exact all i l e

/-- The address stays for a whole life. -/
theorem kept (zone : anchor-310 ≤ k ∧ k ≤ anchor+310) (k0 : -2 ≤ k) (kQ : k ≤ j.s.Q+1) (mn : m ≤ n) (nN : n ≤ N)
    (all : ∀ i, m ≤ i → i ≤ n → member j.A (pt j z k) (date a i)) (c : claim j z k (date a n)) {i : ℕ}
    (l : m ≤ i) (h : i ≤ n) : claim j z k (date a i) := by
  have r := W.run (by omega) k0 kQ mn nN all
  have e := (j.stored W.fund r (date_le.mpr l) (date_le.mpr h)).trans
    (j.stored W.fund r (date_le.mpr mn) le_rfl).symm
  exact ⟨all i l h,by rw [e]; exact c.2⟩

/-- The last life up to a date. -/
theorem life (zone : anchor-310 ≤ k ∧ k ≤ anchor+310) (k0 : -2 ≤ k) (kQ : k ≤ j.s.Q+1) (nN : n ≤ N) (c : claim j z k (date a n)) :
    ∃ m ≤ n, (∀ i, m ≤ i → i ≤ n → claim j z k (date a i)) ∧
      (m = 0 ∨ ∃ m', m = m'+1 ∧ ¬member j.A (pt j z k) (date a m')) := by
  suffices h : ∃ m ≤ n, (∀ i, m ≤ i → i ≤ n → member j.A (pt j z k) (date a i)) ∧
      (m = 0 ∨ ∃ m', m = m'+1 ∧ ¬member j.A (pt j z k) (date a m')) by
    obtain ⟨m,mn,all,e⟩ := h
    exact ⟨m,mn,fun i l h => W.kept (by omega) k0 kQ mn nN all c l h,e⟩
  replace c := c.1
  clear nN
  induction n with
  | zero => exact ⟨0,le_rfl,fun i _ h => by rwa [Nat.le_zero.mp h],.inl rfl⟩
  | succ n ih =>
    by_cases b : member j.A (pt j z k) (date a n)
    · obtain ⟨m,mn,all,e⟩ := ih b
      refine ⟨m,by omega,fun i l h => ?_,e⟩
      rcases Nat.lt_or_ge n i with q|q
      · rwa [show i = n+1 by omega]
      · exact all i l q
    · exact ⟨n+1,le_rfl,fun i l h => by rwa [show i = n+1 by omega],.inr ⟨n,rfl,b⟩⟩

theorem front (zone : anchor-309 ≤ k ∧ k ≤ anchor+309) (k0 : 0 ≤ k) (kQ : k < j.s.Q) : FrontTests j.A (pt j z k) (date a 0) (date a N) := by
  refine ⟨?_,fun y hy v l h => ?_⟩
  · have := W.warm
    change 3*((highN j.s:ℕ):Time) ≤ ((a+0:ℕ):Time)
    exact_mod_cast (by omega : 3*highN j.s ≤ a+0)
  · have big : date a 0 ≤ v+4*j.s.high := l.le.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (by norm_num : (3:Time) ≤ 4) zero_le) _)
    rcases hy with rfl|⟨i,rfl⟩
    · exact W.tests k (by rw [abs_le]; omega) (by omega) (by omega) v big h
    cases i
    · rw [near_left]; exact W.tests _ (by rw [abs_le]; omega) (by omega) (by omega) v big h
    · rw [near_right]; exact W.tests _ (by rw [abs_le]; omega) (by omega) (by omega) v big h

/-- A new claim is a real grant, at the given read. -/
theorem grant_at (zone : anchor-308 ≤ k ∧ k ≤ anchor+308) (k0 : 0 ≤ k) (kQ : k < j.s.Q) (nN : n+1 ≤ N) (old : ¬member j.A (pt j z k) (date a n))
    (new : claim j z k (date a (n+1))) (r : PhysicalRead j.A (pt j z k) t (date a (n+1))) :
    ∃ dir, Restored j.A (pt j z k) dir t (date a (n+1)) (date a (n+1)) := by
  have sw := next_date (j := j) (z := z) (k := k) (a := a) (n := n) (fun e => old (by
    unfold member; rw [←e]; exact new.1))
  have tn : ¬member j.A (pt j z k) t := by
    intro h
    apply old
    have m := max_lt r.before (date_lt.mpr (Nat.lt_succ_self n) : date a n < date a (n+1))
    unfold member at h ⊢
    rcases le_total t (date a n) with q|q
    · rwa [r.held _ q (date_lt.mpr (Nat.lt_succ_self n))]
    · obtain ⟨i,l,_,b,s⟩ := grid_of (j := j) q r.before.le
      have : i = n := by
        have := date_lt.mp (b.trans_lt r.before)
        omega
      subst this
      rwa [s] at h
  have latent := W.graft k (by rw [abs_le]; omega) k0 kQ t _ (date_le.mpr (Nat.zero_le _)) (date_le.mpr nN) r tn new
  have m₀ : (atCell j.A ⟨pt j z k,date a (n+1)⟩).kind = .member := new.1
  have y : (atCell j.A ⟨pt j z k,date a (n+1)⟩).kind.live := by rw [m₀]; trivial
  have inactive : ¬(atCell j.A ⟨pt j z k,t⟩).kind.live := by
    change ¬(j.A.F (j.A.h (pt j z k) t)).kind.live
    rw [latent]; decide
  have held : Gap15.holdsUntil j.A (pt j z k) t (date a (n+1)) := fun _ h => r.held _ h.1 h.2
  obtain ⟨dir,g⟩ := ((j.table W.fund).inward r.called held inactive y (Or.inr m₀)).resolve_left (by simp [m₀])
  exact ⟨dir,r.before,r.short,sw,g,le_rfl,fun y h => by rw [le_antisymm h.2 h.1]; exact new.1⟩

/-- A new claim is a real grant. -/
theorem grant (zone : anchor-308 ≤ k ∧ k ≤ anchor+308) (k0 : 0 ≤ k) (kQ : k < j.s.Q) (nN : n+1 ≤ N) (old : ¬member j.A (pt j z k) (date a n))
    (new : claim j z k (date a (n+1))) :
    ∃ t dir, Restored j.A (pt j z k) dir t (date a (n+1)) (date a (n+1)) ∧ t+j.A.M.P.lower/4 ≤ date a (n+1) ∧
      PhysicalRead j.A (pt j z k) t (date a (n+1)) := by
  have sw := next_date (j := j) (z := z) (k := k) (a := a) (n := n) (fun e => old (by
    unfold member; rw [←e]; exact new.1))
  obtain ⟨t,r,lag⟩ := read_of W (by omega) (by omega) (by omega) nN sw (.inr new.1)
  obtain ⟨dir,g⟩ := W.grant_at (by omega) k0 kQ nN old new r
  exact ⟨t,dir,g,lag,r⟩

/-- Every claim has a run with a known beginning. -/
theorem since (zone : anchor-308 ≤ k ∧ k ≤ anchor+308) (k0 : 0 ≤ k) (kQ : k < j.s.Q) (nN : n ≤ N) (c : claim j z k (date a n)) :
    ∃ m ≤ n, Since j (date a 0) (pt j z k) (date a m) (date a n) ∧
      (∀ i, m ≤ i → i ≤ n → claim j z k (date a i)) := by
  obtain ⟨m,mn,all,e⟩ := W.life (by omega) (by omega) (by omega) nN c
  refine ⟨m,mn,⟨W.run (by omega) (by omega) (by omega) mn nN fun i l h => (all i l h).1,?_⟩,all⟩
  rcases e with rfl|⟨m',rfl,old⟩
  · exact .inl rfl
  obtain ⟨t,dir,r,_,_⟩ := W.grant (by omega) k0 kQ (by omega) old (all _ le_rfl mn)
  exact .inr ⟨date_le.mpr (Nat.zero_le _),j.fresh_run W.fund (W.front (by omega) k0 kQ) (date_lt.mpr (Nat.succ_pos _))
    (date_le.mpr (by omega)) r⟩

/-- A contact lasts as long as both claims. -/
theorem contact_lasts (zone : anchor-307 ≤ k ∧ k ≤ anchor+307) (k0 : 0 ≤ k) (kQ : k+1 < j.s.Q) (late : 43*highN j.s ≤ n) (nm : n ≤ m) (mN : m ≤ N)
    (l : ∀ i, n ≤ i → i ≤ m → claim j z k (date a i)) (r : ∀ i, n ≤ i → i ≤ m → claim j z (k+1) (date a i))
    (hit : j.contact (pt j z k) true (date a n)) : j.contact (pt j z k) true (date a m) := by
  have glue {q : ℤ} (qZone : anchor-308 ≤ q ∧ q ≤ anchor+308) (q0 : 0 ≤ q) (qQ : q < j.s.Q) (h : ∀ i, n ≤ i → i ≤ m → claim j z q (date a i)) :
      ∃ m' ≤ n, Since j (date a 0) (pt j z q) (date a m') (date a m) := by
    obtain ⟨m',mn,s,all⟩ := W.since (by omega) q0 qQ (nm.trans mN) (h n le_rfl nm)
    refine ⟨m',mn,W.run (by omega) (by omega) (by omega) (mn.trans nm) mN fun i x y => ?_,s.start⟩
    rcases le_total i n with e|e
    · exact (all i x e).1
    · exact (h i e y).1
  obtain ⟨x,xn,X⟩ := glue (by omega) k0 (by omega) l
  obtain ⟨y,yn,Y⟩ := glue (by omega) (by omega) kQ r
  refine link_lasts (dir := true) (w := date a 0) W.fund X (by rwa [near_right]) ?_ (date_le.mpr nm)
    (date_le.mpr xn) (date_le.mpr yn) hit
  change date a 0+43*((highN j.s:ℕ):Time) ≤ _
  unfold date
  exact_mod_cast (by omega : a+0+43*highN j.s ≤ a+n)

end Window
end
end Gacs.Paper.Contested
