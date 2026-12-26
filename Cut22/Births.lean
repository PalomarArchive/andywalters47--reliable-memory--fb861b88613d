module

public import Cut22.Loads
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

/-! A new claim of a window: its donor, the donor's rear, and the donor's mark soon after. -/

@[expose] public section

namespace Gacs.Paper.Contested
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

/-- A new member starts unmarked and with no announcement. -/
theorem newborn {s : Level} {i : Ten.Input (Control.S s)} {z : Control.D s} (f : Follows i z)
    (old : i.center.2.kind = .latent) (new : z.kind = .member) :
    z.repair.decaying = false ∧ z.death.dying = false := by
  have each {e : Edit s} (w : Wake i e) (m : e.kind = .member) : e.death = Fourteen.fresh p₁ := by
    cases w with
    | hold =>
      change i.center.2.kind = .member at m
      exact False.elim (Kind.noConfusion (old.symm.trans m))
    | _ => rfl
  have init := each (change_latent i f.clean old) (f.kind.symm.trans new)
  obtain ⟨v,rfl⟩ := f.on (by simp [new])
  refine ⟨?_,?_⟩
  · rw [put_repair]
    have no : ¬Control.continuing i (change i) := by
      unfold Control.continuing
      rw [old]
      simp [Kind.live]
    simp only [D.repair,Control.assembled,ite_eq_right no]
  · rw [put_death]
    change (change i).death.dying = _
    rw [init]
    rfl

/-- A member wish shown now was granted by the stored state of the previous read. -/
theorem past_giver {s : Level} {i : Ten.Input (Control.S s)} {z : Control.D s} (rule : Follows i z)
    (occ : z.kind ≠ .vac) (dir : Bool) (showing : z.repair.wish (!dir) = .member) : canGive i.center.2.repair dir := by
  obtain ⟨x,rfl⟩ := rule.on occ
  rw [put_repair] at showing
  simp only [D.repair,D.actor,Control.assembled] at showing
  by_cases c : wishStep i (!dir) = Kind.member
  · have := ((wish_member i (!dir)).mp c).1.2
    rwa [Bool.not_not] at this
  simp [c] at showing

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n m u w u' w' : ℕ} {t v : Time} {dir : Bool}

/-- A contact between two members is seen by the raw read, whatever stands in between. -/
theorem raw_contact {x : ℤ} (l : member j.A x t) (r : member j.A (Gap15.near j.A x dir) t)
    (test : guard j.M j.A.h x t true) (s : j.contact x dir t) : paired (repairCells (heard j.fields x t)) dir := by
  have a : (view j.A.M.L j.A.F j.A.M.B (atTime j.A.h t) x).adjacent dir := (j.contact_at l r test).1 s.2.2.2.1
  have eq := (location j.A.M.L j.A.F a).2.2
  refine raw_pair j.fields (y := x) (t := t) (j := dir) ⟨a,?_⟩
  simp only [Seventeen.neighborsAt,basis,eq]
  exact s

theorem partner_of (h : touch j z a n (edge k dir)) :
    claim j z k (date a n) ∧ claim j z (mate k dir) (date a n) ∧ j.contact (pt j z k) dir (date a n) := by
  cases dir
  · obtain ⟨l,r,s⟩ := h
    change claim j z (k-1) _ at l
    change claim j z (k-1+1) _ at r
    change j.contact (pt j z (k-1)) true _ at s
    rw [show k-1+1 = k by ring] at r
    refine ⟨r,l,?_⟩
    have := opposite_contact (j := j) (x := pt j z (k-1)) (dir := true) (t := date a n) |>.mpr s
    rwa [near_right,show k-1+1 = k by ring] at this
  · exact h

namespace Window
variable {anchor : ℤ} (W : Window j z a N anchor)
include W

/-- A claim whose inner sides are linked is not exposed. -/
theorem covered (zone : anchor-308 ≤ k ∧ k ≤ anchor+308) (k0 : 0 ≤ k) (kQ : k < j.s.Q) (nN : n ≤ N) (c : claim j z k (date a n))
    (h : ∀ dir, Contested.inner j k dir → touch j z a n (edge k dir)) : ¬anyExposed (ear j z a n k) := by
  rintro ⟨dir,e⟩
  have here : (repairCells (ear j z a n k)).center = atCell j.A ⟨pt j z k,date a n⟩ := by
    change (j.fields.repair _).toActor.toCell = _
    rw [j.fields.actor]
    rfl
  obtain ⟨open',no⟩ := (member_exposed _ dir (by rw [here]; exact c.1)).mp e
  rw [here] at no
  have i : Contested.inner j k dir := by_contra fun q => no ((end_iff c k0 kQ).mpr q)
  obtain ⟨_,b,s⟩ := partner_of (h dir i)
  exact open' (raw_contact c.1 (by rw [near_mate]; exact b.1)
    (W.guards (by omega) (by omega) (by omega) (date_le.mpr (Nat.zero_le _)) (date_le.mpr nN)) s)

/-- Before a claim is written its site held the claim or was latent. -/
theorem before (zone : anchor-308 ≤ k ∧ k ≤ anchor+308) (k0 : 0 ≤ k) (kQ : k < j.s.Q) (wN : w ≤ N) (c : Call j z a k u w) (now : claim j z k (date a w)) :
    claim j z k (date a u) ∨
      (¬member j.A (pt j z k) (date a u) ∧ (j.A.F (j.A.h (pt j z k) (date a u))).kind = .latent) := by
  have uw := c.lt
  by_cases h : member j.A (pt j z k) (date a u)
  · left
    have held := c.spread.2.2.1
    have run := W.run (by omega) (k := k) (m := u) (n := w) (by omega) (by omega) uw.le (by omega) (fun i l e => by
      rcases Nat.lt_or_ge i w with q|q
      · unfold member; rw [held i l q]; exact h
      · rw [show i = w by omega]; exact now.1)
    exact ⟨h,by rw [←j.stored W.fund run (date_le.mpr uw.le) le_rfl]; exact now.2⟩
  right
  obtain ⟨t,r,row⟩ := c.read
  have col : j.A.h (pt j z k) t = j.A.h (pt j z k) (date a u) := congrFun row (pt j z k)
  have latent := W.graft k (by rw [abs_le]; omega) k0 kQ t _ (date_le.mpr (Nat.zero_le _)) (date_le.mpr (by omega)) r
    (by unfold member at h ⊢; rwa [col]) now
  rw [col] at latent
  exact ⟨h,latent⟩

/-- A stored donor permission comes from a call of the same claim which read a linked and unannounced rear. -/
theorem rear_read (zone : anchor-308 ≤ k ∧ k ≤ anchor+308) (k0 : 0 ≤ k) (kQ : k < j.s.Q) (late : 2*highN j.s ≤ n) (nN : n ≤ N) (on : claim j z k (date a n))
    (g : canGive (j.fields.repair (j.A.h (pt j z k) (date a n))) dir) :
    ∃ u w, Call j z a k u w ∧ w ≤ n ∧ n < w+highN j.s ∧
      j.A.h (pt j z k) (date a n) = j.A.h (pt j z k) (date a w) ∧ claim j z k (date a u) ∧
      Contested.inner j k dir ∧ touch j z a u (edge k dir) ∧
      (j.A.F (j.A.h (pt j z (mate k dir)) (date a u))).dying.self = false := by
  obtain ⟨u,w,c,wn,nw,stay⟩ := W.last_call (by omega) (by omega) (by omega) late nN on.1
  have same := stay n wn le_rfl
  have now : claim j z k (date a w) := by
    have := on
    unfold claim member Stage.markAt at this ⊢
    rwa [←same]
  rw [same] at g
  obtain ⟨rear,calm⟩ := giver_rear (j.physical (atTime j.A.h (date a u)) (pt j z k) _ c.made) g
  have adj : (j.readControl (pt j z k) (date a u)).adjacent dir = true := rear.1.1
  have site : (j.readControl (pt j z k) (date a u)).side dir =
      j.cell (j.A.h (Gap15.near j.A (pt j z k) dir) (date a u)) := Chain.siteAt adj
  have pair := rear.1.2
  change siblings (cells (j.readControl (pt j z k) (date a u))).center
    ((j.readControl (pt j z k) (date a u)).side dir).2.repair.toActor.toCell dir at pair
  rw [site] at pair
  have hit : j.contact (pt j z k) dir (date a u) := pair
  have old : claim j z k (date a u) := by
    rcases W.before (by omega) k0 kQ (by omega) c now with h|⟨_,h⟩
    · exact h
    have l : (j.A.F (j.A.h (pt j z k) (date a u))).kind.live := hit.1
    rw [h] at l
    exact (by decide : ¬Kind.latent.live) l |>.elim
  have i : Contested.inner j k dir := by_contra fun q => rear.2 ((end_iff old k0 kQ).mpr q)
  refine ⟨u,w,c,wn,nw,same,old,i,W.meets (by omega) k0 kQ (by have := c.lt; omega) old i hit,?_⟩
  rw [site,near_mate] at calm
  exact calm

/-- The donor's rear is linked from an upper dwell before the child's read to four after it. -/
theorem rear_span (zone : anchor-306 ≤ k ∧ k ≤ anchor+306) (k0 : 0 ≤ k) (kQ : k < j.s.Q) (late : 50*highN j.s ≤ u) (uN : u ≤ N) (on : claim j z k (date a u))
    (g : canGive (j.fields.repair (j.A.h (pt j z k) (date a u))) dir)
    (sign : (j.fields.repair (j.A.h (pt j z k) (date a u))).wish (!dir) = .member) :
    ∀ n, u ≤ n+highN j.s → n ≤ u+4*highN j.s → n ≤ N → touch j z a n (edge k dir) := by
  obtain ⟨v,c,C,cu,uc,same,on1,i,_,_⟩ := W.rear_read (by omega) k0 kQ (by omega) uN on g
  have s1 := C.spread
  have sign' := sign
  rw [same] at sign'
  have g1 : canGive (j.fields.repair (j.A.h (pt j z k) (date a v))) dir :=
    past_giver (j.physical (atTime j.A.h (date a v)) (pt j z k) _ C.made) (by
      have : (j.A.F (j.A.h (pt j z k) (date a u))).kind = .member := g.1
      rw [same] at this
      change (j.A.F (j.A.h (pt j z k) (date a c))).kind ≠ .vac
      rw [this]; decide) dir sign'
  obtain ⟨v0,c0,C0,cv,vc,_,on0,_,hit,calm⟩ := W.rear_read (by omega) k0 kQ (n := v) (by omega) (by omega) on1 g1
  have s0 := C0.spread
  have H := lag_high j.s
  have slack := lag_slack j.s
  have ap := (W.apart (by omega) (by omega) (by omega) C0 C (by have := lag_pos j.s; omega) (by omega) (.inl on1.1)).2
  have e0 : 0 ≤ edge k dir ∧ edge k dir+1 < j.s.Q := by
    cases dir
    · change 0 < k at i; constructor <;> simp only [edge,Bool.false_eq_true,ite_false] <;> omega
    · change k < j.s.Q-1 at i; constructor <;> simp only [edge,ite_true] <;> omega
  have m0 : 0 ≤ mate k dir ∧ mate k dir < j.s.Q := by
    cases dir
    · simp only [edge,mate,Bool.false_eq_true,ite_false] at e0 ⊢; omega
    · simp only [edge,mate,ite_true] at e0 ⊢; omega
  obtain ⟨_,peer,_⟩ := partner_of hit
  intro n l h nN
  have rear (r : ℕ) (x : v0 ≤ r) (y : r ≤ n) : claim j z (mate k dir) (date a r) :=
    W.lives (by unfold mate;split <;> omega) m0.1 m0.2 x (by omega) (by omega) peer calm
  have donor (r : ℕ) (x : v0 ≤ r) (y : r ≤ n) : claim j z k (date a r) := by
    rcases le_total r v with q|q
    · exact W.steady (by omega) k0 kQ (by omega) (by omega) on0.1 on1 x q
    rcases le_total r u with q'|q'
    · exact W.steady (by omega) k0 kQ (by omega) uN on1.1 on q q'
    · refine W.lives (by omega) k0 kQ q' (by omega) (by omega) on ?_
      have : (j.fields.repair (j.A.h (pt j z k) (date a u))).dying.self = false := g.2.2.2.2.2.2.1
      rw [←j.fields.actor]
      exact this
  have both (r : ℕ) (x : v0 ≤ r) (y : r ≤ n) : claim j z (edge k dir) (date a r) ∧ claim j z (edge k dir+1) (date a r) := by
    have A := rear r x y
    have B := donor r x y
    cases dir
    · change claim j z (k-1) _ at A
      refine ⟨A,?_⟩
      change claim j z (k-1+1) _
      rwa [show k-1+1 = k by ring]
    · exact ⟨B,A⟩
  exact ⟨(both n (by omega) le_rfl).1,(both n (by omega) le_rfl).2,
    W.contact_lasts (by unfold edge;split <;> omega) e0.1 e0.2 (n := v0) (by omega) (by omega) nN (fun r x y => (both r x y).1)
      (fun r x y => (both r x y).2) hit.2.2⟩

end Window
end
end Gacs.Paper.Contested
