module

public import Cont.Tinted
public import Cont.Ageband

/-! **A window for one class of claims, part two**: loads, sides, births and donors. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n m u w u' w' b e c : ℕ} {t v : Time} {dir : Bool} {κ : ℕ → ℤ → Prop}

namespace Tint
variable (W : Tint j z a N κ)
include W

theorem meets (k0 : 0 ≤ k) (kQ : k < j.s.Q) (nN : n ≤ N) (c : claim j z k (date a n)) (hc : κ n k) (i : SteadyBirth.inner j k dir)
    (hit : j.contact (pt j z k) dir (date a n)) : touch j z a n (edge k dir) := by
  have m := W.pure k dir n nN c hc
    (fun e => (end_iff c k0 kQ).mp e i) hit
  have M := j.open_match c.1 m hit
  have there : claim j z (mate k dir) (date a n) := by
    rw [near_mate] at m M
    refine ⟨m,M.next.trans ?_⟩
    rw [c.2]
    cases dir <;> simp only [sign,mate,Bool.false_eq_true,ite_false,ite_true]; ring
  cases dir
  · change touch j z a n (k-1)
    refine ⟨there,by rwa [show k-1+1 = k by ring],?_⟩
    have := opposite_contact (j := j) (x := pt j z k) (dir := false) (t := date a n) |>.mpr hit
    rwa [near_left] at this
  · exact ⟨c,there,hit⟩

/-- A side which is not exposed is linked. -/
theorem linked (k0 : 0 ≤ k) (kQ : k < j.s.Q) (nN : n ≤ N) (c : claim j z k (date a n)) (hc : κ n k) (i : SteadyBirth.inner j k dir)
    (h : ¬anyExposed (ear j z a n k)) : touch j z a n (edge k dir) :=
  W.meets k0 kQ nN c hc i (heardSibling (f := j.fields) c.1 (fun e => (end_iff c k0 kQ).mp e i) h)

/-- At a clean read both inner sides are linked and no partner carries more. -/
theorem settled (k0 : 0 ≤ k) (kQ : k < j.s.Q) (nN : n ≤ N) (c : claim j z k (date a n)) (hc : κ n k) (i : SteadyBirth.inner j k dir)
    (h : ¬anyExposed (ear j z a n k)) (g : ¬Fourteen.higher (ear j z a n k)) :
    touch j z a n (edge k dir) ∧ load j z a n (mate k dir) ≤ load j z a n k := by
  have := clean_side (f := j.fields) (dir := dir) c.1 (fun e => (end_iff c k0 kQ).mp e i) h g
  refine ⟨W.linked k0 kQ nN c hc i h,?_⟩
  have := this.2
  rwa [near_mate] at this

/-- A linked side protects from the Die timer. -/
theorem backed (k0 : 0 ≤ k) (kQ : k < j.s.Q) (nN : n ≤ N) (h : touch j z a n (edge k dir)) :
    supportsAt (Control.cells (j.readControl (pt j z k) (date a n))) dir := by
  have both : claim j z k (date a n) ∧ claim j z (mate k dir) (date a n) ∧ j.contact (pt j z k) dir (date a n) := by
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
  obtain ⟨c,e,s⟩ := both
  have peer : member j.A (Gap15.near j.A (pt j z k) dir) (date a n) := by rw [near_mate]; exact e.1
  obtain ⟨adj,site⟩ := j.contact_on s.2.2.2.1 c.1 peer
    (W.guards (by omega) (by omega) (date_le.mpr (Nat.zero_le _)) (date_le.mpr nN))
  refine ⟨⟨adj,?_⟩,fun _ => ?_⟩
  · change siblings (Control.cells (j.readControl (pt j z k) (date a n))).center
      ((j.readControl (pt j z k) (date a n)).side dir).2.repair.toActor.toCell dir
    rw [site]
    exact s
  · change ((j.readControl (pt j z k) (date a n)).side dir).2.kind = .member
    rw [site]
    exact peer

/-- A claim which is lost at a commit is no member any more. -/
theorem lost (k0 : 0 ≤ k) (kQ : k < j.s.Q) (wN : w ≤ N) (c : Call j z a k u w) (on : claim j z k (date a u))
    (off : ¬claim j z k (date a w)) : ¬member j.A (pt j z k) (date a w) := by
  intro h
  have uw := c.lt
  have held := c.spread.2.2.1
  have run := W.run (k := k) (m := u) (n := w) (by omega) (by omega) uw.le wN (fun i l e => by
    rcases Nat.lt_or_ge i w with q|q
    · unfold member; rw [held i l q]; exact on.1
    · rwa [show i = w by omega])
  exact off ⟨h,by rw [j.stored W.fund run (date_le.mpr uw.le) le_rfl]; exact on.2⟩

/-- A claim is lost only after an open read, or when it is retired. -/
theorem dead (k0 : 0 ≤ k) (kQ : k < j.s.Q) (wN : w ≤ N) (c : Call j z a k u w) (on : claim j z k (date a u))
    (off : ¬claim j z k (date a w)) : retires j z k (date a u) ∨ ∃ dir, SteadyBirth.inner j k dir ∧ ¬touch j z a u (edge k dir) := by
  have uw := c.lt
  have gone := W.lost k0 kQ wN c on off
  rcases departure (j.physical (atTime j.h (date a u)) (pt j z k) _ c.made) on.1 gone with ⟨e,doom⟩|⟨_,_,why⟩
  · exact .inl ⟨on,e,doom⟩
  let i := j.readControl (pt j z k) (date a u)
  have mem : i.center.2.kind = .member := on.1
  obtain ⟨dir,x,y⟩ := charged_open i mem ((member_charged i mem).mpr why)
  exact .inr ⟨dir,by_contra fun q => y ((end_iff on k0 kQ).mpr q),fun q => x (W.backed k0 kQ (by omega) q)⟩

/-- A claim whose inner sides are linked is not exposed. -/
theorem covered (k0 : 0 ≤ k) (kQ : k < j.s.Q) (nN : n ≤ N) (c : claim j z k (date a n))
    (h : ∀ dir, SteadyBirth.inner j k dir → touch j z a n (edge k dir)) : ¬anyExposed (ear j z a n k) := by
  rintro ⟨dir,e⟩
  have here : (repairCells (ear j z a n k)).center = atCell j.A ⟨pt j z k,date a n⟩ := by
    change (j.fields.repair _).toActor.toCell = _
    rw [j.fields.actor]
    rfl
  obtain ⟨open',no⟩ := (member_exposed _ dir (by rw [here]; exact c.1)).mp e
  rw [here] at no
  have i : SteadyBirth.inner j k dir := by_contra fun q => no ((end_iff c k0 kQ).mpr q)
  obtain ⟨_,b,s⟩ := partner_of (h dir i)
  exact open' (raw_contact c.1 (by rw [near_mate]; exact b.1)
    (W.guards (by omega) (by omega) (date_le.mpr (Nat.zero_le _)) (date_le.mpr nN)) s)

/-- Before a claim is written its site held the claim or was latent. -/
theorem before (k0 : 0 ≤ k) (kQ : k < j.s.Q) (wN : w ≤ N) (c : Call j z a k u w) (now : claim j z k (date a w)) (hc : κ w k) :
    claim j z k (date a u) ∨
      (¬member j.A (pt j z k) (date a u) ∧ (j.A.F (j.A.h (pt j z k) (date a u))).kind = .latent) := by
  have uw := c.lt
  by_cases h : member j.A (pt j z k) (date a u)
  · left
    have held := c.spread.2.2.1
    have run := W.run (k := k) (m := u) (n := w) (by omega) (by omega) uw.le (by omega) (fun i l e => by
      rcases Nat.lt_or_ge i w with q|q
      · unfold member; rw [held i l q]; exact h
      · rw [show i = w by omega]; exact now.1)
    exact ⟨h,by rw [←j.stored W.fund run (date_le.mpr uw.le) le_rfl]; exact now.2⟩
  right
  obtain ⟨t,r,row⟩ := c.read
  have col : j.A.h (pt j z k) t = j.A.h (pt j z k) (date a u) := congrFun row (pt j z k)
  have latent := W.graft k k0 kQ t _ (by omega) r
    (by unfold member at h ⊢; rwa [col]) now hc
  rw [col] at latent
  exact ⟨h,latent⟩

/-- A claim which holds at the read and at the commit of a call holds in between, so its class stays. -/
theorem through (c : Call j z a k u w) (wN : w ≤ N) (old : claim j z k (date a u)) (now : claim j z k (date a w)) : κ u k ↔ κ w k := by
  have s := c.spread
  refine W.same c.lt.le wN fun q x y => ?_
  rcases Nat.lt_or_ge q w with h|h
  · unfold claim member Stage.markAt at old ⊢
    rwa [s.2.2.1 q x h]
  · rwa [show q = w by omega]

/-- A stored donor permission comes from a call of the same claim which read a linked and unannounced rear. -/
theorem rear_read (k0 : 0 ≤ k) (kQ : k < j.s.Q) (late : 2*highN j.s ≤ n) (nN : n ≤ N) (on : claim j z k (date a n)) (hc : κ n k)
    (g : canGive (j.fields.repair (j.A.h (pt j z k) (date a n))) dir) :
    ∃ u w, Call j z a k u w ∧ w ≤ n ∧ n < w+highN j.s ∧
      j.A.h (pt j z k) (date a n) = j.A.h (pt j z k) (date a w) ∧ claim j z k (date a u) ∧ κ u k ∧
      SteadyBirth.inner j k dir ∧ touch j z a u (edge k dir) ∧
      (j.A.F (j.A.h (pt j z (mate k dir)) (date a u))).dying.self = false := by
  obtain ⟨u,w,c,wn,nw,stay⟩ := W.last_call (by omega) (by omega) late nN on.1
  have same := stay n wn le_rfl
  have now : claim j z k (date a w) := by
    have := on
    unfold claim member Stage.markAt at this ⊢
    rwa [←same]
  have hw : κ w k := (W.same wn nN fun q x y => by
    have := on
    unfold claim member Stage.markAt at this ⊢
    rwa [stay q x y,←same]).mpr hc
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
    rcases W.before k0 kQ (by omega) c now hw with h|⟨_,h⟩
    · exact h
    have l : (j.A.F (j.A.h (pt j z k) (date a u))).kind.live := hit.1
    rw [h] at l
    exact (by decide : ¬Kind.latent.live) l |>.elim
  have hu : κ u k := (W.through c (by omega) old now).mpr hw
  have i : SteadyBirth.inner j k dir := by_contra fun q => rear.2 ((end_iff old k0 kQ).mpr q)
  refine ⟨u,w,c,wn,nw,same,old,hu,i,W.meets k0 kQ (by have := c.lt; omega) old hu i hit,?_⟩
  rw [site,near_mate] at calm
  exact calm

/-- One step back from a running counter. -/
theorem back (k0 : 0 ≤ k) (kQ : k < j.s.Q) (late : 2*highN j.s ≤ n) (nN : n ≤ N) (on : claim j z k (date a n)) (hc : κ n k)
    (low : meter j z a n k < Control.releaseDelay) :
    ∃ u w, Call j z a k u w ∧ w ≤ n ∧ n < w+highN j.s ∧ claim j z k (date a u) ∧ κ u k ∧ cleanRead j z a u k ∧
      meter j z a u k ≤ meter j z a n k+1 := by
  obtain ⟨u,w,c,wn,nw,stay⟩ := W.last_call (by omega) (by omega) late nN on.1
  have same := stay n wn le_rfl
  have now : claim j z k (date a w) := by
    have := on
    unfold claim member Stage.markAt at this ⊢
    rwa [←same]
  have eq : meter j z a w k = meter j z a n k := by unfold meter; rw [same]
  have uw := c.lt
  have hw : κ w k := (W.same wn nN fun q x y => by
    have := on
    unfold claim member Stage.markAt at this ⊢
    rwa [stay q x y,←same]).mpr hc
  have old : claim j z k (date a u) := by
    by_contra no
    have no' : ¬member j.A (pt j z k) (date a u) := by
      intro h
      have held := c.spread.2.2.1
      have run := W.run (k := k) (m := u) (n := w) (by omega) (by omega) uw.le (by omega) (fun i l e => by
        rcases Nat.lt_or_ge i w with q|q
        · unfold member; rw [held i l q]; exact h
        · rw [show i = w by omega]; exact now.1)
      exact no ⟨h,by rw [←j.stored W.fund run (date_le.mpr uw.le) le_rfl]; exact now.2⟩
    obtain ⟨t,r,row⟩ := c.read
    have col : j.A.h (pt j z k) t = j.A.h (pt j z k) (date a u) := congrFun row (pt j z k)
    have latent := W.graft k k0 kQ t _ (by omega) r
      (by unfold member at no' ⊢; rwa [col]) now hw
    rw [col] at latent
    have full := j.clearClock.birth _ _ c.made latent now.1
    have : meter j z a w k = Control.releaseDelay := by
      unfold meter; rw [full]; rfl
    omega
  obtain ⟨x,y⟩ := c.meter_back old now (by omega)
  exact ⟨u,w,c,wn,nw,old,(W.through c (by omega) old now).mpr hw,x,by omega⟩

/-- Both partners were linked for more than an upper dwell before a release. -/
theorem long_link (k0 : 0 ≤ k) (kQ : k < j.s.Q) (late : 48*highN j.s ≤ u) (uN : u ≤ N) (on : claim j z k (date a u)) (hc : κ u k)
    (now : cleanRead j z a u k) (one : meter j z a u k = 1) (i : SteadyBirth.inner j k dir) :
    ∀ n, u ≤ n+highN j.s → n ≤ u → touch j z a n (edge k dir) := by
  have big : 3 < Control.releaseDelay := by decide
  obtain ⟨u1,w1,c1,a1,b1,on1,h1,clean1,m1⟩ := W.back k0 kQ (by omega) uN on hc (by omega)
  have s1 := c1.spread
  obtain ⟨u2,w2,c2,a2,b2,on2,h2,clean2,_⟩ := W.back k0 kQ (n := u1) (by omega) (by omega) on1 h1 (by omega)
  have s2 := c2.spread
  have H := lag_high j.s
  have slack := lag_slack j.s
  have ap := (W.apart (by omega) (by omega) c2 c1 (by have := lag_pos j.s; omega) (by omega) (.inl on1.1)).2
  have t0 := (W.settled k0 kQ uN on hc i now.1 now.2).1
  have t1 := (W.settled k0 kQ (by omega) on1 h1 i clean1.1 clean1.2).1
  have t2 := (W.settled k0 kQ (by omega) on2 h2 i clean2.1 clean2.2).1
  have e0 : 0 ≤ edge k dir ∧ edge k dir+1 < j.s.Q := by
    cases dir
    · change 0 < k at i; constructor <;> simp only [edge,Bool.false_eq_true,ite_false] <;> omega
    · change k < j.s.Q-1 at i; constructor <;> simp only [edge,ite_true] <;> omega
  intro n un nu
  have edges {m : ℕ} (mN : m ≤ N) (hm : κ m k) (t : touch j z a m (edge k dir)) : κ m (edge k dir) ∧ κ m (edge k dir+1) := by
    have l := W.link mN t
    cases dir
    · simp only [edge,Bool.false_eq_true,ite_false] at l ⊢
      rw [show k-1+1 = k by ring] at l ⊢
      exact ⟨l.mpr hm,hm⟩
    · simp only [edge,ite_true] at l ⊢
      exact ⟨hm,l.mp hm⟩
  have q0 := edges uN hc t0
  have q1 := edges (by omega) h1 t1
  have q2 := edges (by omega) h2 t2
  have whole (q : ℤ) (q0 : 0 ≤ q) (qQ : q < j.s.Q) (k0 : κ u q) (k1 : κ u1 q) (x0 : claim j z q (date a u)) (x1 : claim j z q (date a u1))
      (x2 : claim j z q (date a u2)) (r : ℕ) (l : u2 ≤ r) (h : r ≤ u) : claim j z q (date a r) := by
    rcases le_total r u1 with g|g
    · exact W.steady q0 qQ (by omega) (by omega) x2.1 x1 k1 l g
    · exact W.steady q0 qQ (by omega) uN x1.1 x0 k0 g h
  have L := whole (edge k dir) e0.1 (by omega) q0.1 q1.1 t0.1 t1.1 t2.1
  have R := whole (edge k dir+1) (by omega) e0.2 q0.2 q1.2 t0.2.1 t1.2.1 t2.2.1
  exact ⟨L n (by omega) nu,R n (by omega) nu,W.contact_lasts e0.1 e0.2 (n := u2) (by omega) (by omega) (by omega)
    (fun r x y => L r x (by omega)) (fun r x y => R r x (by omega)) q2.1 t2.2.2⟩

theorem arc (k0 : 0 ≤ k) (kQ : k < j.s.Q) (bN : c ≤ N) (on : ∀ n, b ≤ n → n ≤ c → claim j z k (date a n)) :
    Locus.ServiceArc j.fields (pt j z k) (date a b) (date a c) := by
  refine ⟨j.ground,rfl,j.writes,j.clearClock.active,fun t h => ?_,fun t h => W.sees (by omega) (by omega)
    ((date_le.mpr (Nat.zero_le _)).trans h.1) (h.2.trans (date_le.mpr bN))⟩
  obtain ⟨i,l,e,_,s⟩ := grid_of (j := j) h.1 h.2
  change (j.A.F (j.A.h (pt j z k) t)).kind = .member
  rw [s]
  exact (on i l e).1

omit W in
/-- The reads of the interval are the reads of its dates. -/
theorem ears {P : Ten.Input (Repair j.s) → Prop} (all : ∀ n, b ≤ n → n ≤ c → P (ear j z a n k)) :
    ∀ t ∈ Set.Icc (date a b) (date a c), P (j.fields.input (Gap15.Fields.nearby (A := j.A) (pt j z k) t)) := by
  intro t h
  obtain ⟨i,l,e,_,s⟩ := grid_of (j := j) h.1 h.2
  have row : atTime j.A.h t = atTime j.A.h (date a i) := funext s
  have := all i l e
  unfold ear heard Gap15.Fields.nearby at this
  unfold Gap15.Fields.nearby
  rwa [row]

/-- An unmarked claim which is never settled is marked within 3,200,007 upper dwells. -/
theorem waits (k0 : 0 ≤ k) (kQ : k < j.s.Q) (cN : c ≤ N) (bc : b ≤ c)
    (all : ∀ n, b ≤ n → n ≤ c → claim j z k (date a n) ∧ κ n k ∧ ¬stamp j z a n k ∧ ¬∀ dir, SteadyBirth.inner j k dir →
      touch j z a n (edge k dir) ∧ load j z a n (mate k dir) ≤ load j z a n k) : c ≤ b+3200007*highN j.s := by
  by_contra! far
  have arc := W.arc k0 kQ cN fun n l h => (all n l h).1
  refine (all c bc le_rfl).2.2.1 (arc.marked (ears (P := fun i => anyExposed i ∨ Fourteen.higher i) fun n l h => ?_) ?_)
  · by_contra q
    rw [not_or] at q
    exact (all n l h).2.2.2 fun dir i => W.settled k0 kQ (by omega) (all n l h).1 (all n l h).2.1 i q.1 q.2
  · change ((a+b:ℕ):Time)+3200007*((highN j.s:ℕ):Time) ≤ ((a+c:ℕ):Time)
    exact_mod_cast (by omega : a+b+3200007*highN j.s ≤ a+c)

/-- A marked claim which is always open dies within 6,000 upper dwells. -/
theorem falls (k0 : 0 ≤ k) (kQ : k < j.s.Q) (cN : c ≤ N)
    (all : ∀ n, b ≤ n → n ≤ c → claim j z k (date a n) ∧ κ n k ∧ stamp j z a n k ∧
      ∃ dir, SteadyBirth.inner j k dir ∧ ¬touch j z a n (edge k dir)) : c ≤ b+6000*highN j.s := by
  by_contra! far
  have arc := W.arc k0 kQ cN fun n l h => (all n l h).1
  refine arc.dies (fun t h => ?_) (ears (P := anyExposed) fun n l h => ?_) ?_
  · obtain ⟨i,l,e,_,s⟩ := grid_of (j := j) h.1 h.2
    rw [s]
    exact (all i l e).2.2.1
  · obtain ⟨on,hn,_,dir,i,no⟩ := all n l h
    by_contra q
    exact no (W.linked k0 kQ (by omega) on hn i q)
  · change ((a+b:ℕ):Time)+6000*((highN j.s:ℕ):Time) ≤ ((a+c:ℕ):Time)
    exact_mod_cast (by omega : a+b+6000*highN j.s ≤ a+c)

theorem birth (k0 : 0 ≤ k) (kQ : k < j.s.Q) (late : 50*highN j.s ≤ u) (wN : w ≤ N) (c : Call j z a k u w)
    (no : ¬claim j z k (date a u)) (now : claim j z k (date a w)) (hc : κ w k) : ∃ dir, Birth j z a N k u w dir := by
  have s := c.spread
  have uw := c.lt
  obtain ⟨gone,latent⟩ := (W.before k0 kQ wN c now hc).resolve_left no
  obtain ⟨n,rfl⟩ : ∃ n, w = n+1 := ⟨w-1,by omega⟩
  obtain ⟨t,r,_,floor⟩ := c.real
  have row : ∀ y, j.A.h y t = j.A.h y (date a u) := fun y => by
    have := floor_state (j := j) y t
    rwa [floor] at this
  have old : ¬member j.A (pt j z k) (date a n) := by
    unfold member; rw [s.2.2.1 n (by omega) (by omega)]; exact gone
  obtain ⟨dir,R⟩ := W.grant_at k0 kQ wN old now hc r
  have F := W.front k0 kQ
  have early : date a 0 < date a (n+1) := date_lt.mpr (Nat.succ_pos _)
  obtain ⟨parent,kin⟩ := R.parent j.ground (j.protocol W.fund) F early (date_le.mpr wN)
  obtain ⟨_,_,gives,shown,count⟩ := R.born.issued now.1 j.heal
  rw [near_mate] at parent kin gives shown count
  have M := j.open_match now.1 (parent.live _ ⟨parent.first,le_rfl⟩) kin
  have addr : (j.markAt (pt j z (mate k dir)) (date a (n+1))).addr.val = mate k dir := by
    refine M.next.trans ?_
    rw [show (j.markAt (pt j z k) (date a (n+1))).toCell.addr.val = k from now.2]
    cases dir
    · simp only [Twelve.sign,mate,Bool.false_eq_true,ite_false]; ring
    · simp only [Twelve.sign,mate,ite_true]
  have low : 0 ≤ mate k dir := by have := M.that.2.1; rwa [addr] at this
  have high : mate k dir < j.s.Q := by have := M.that.2.2; rwa [addr] at this
  have donor : claim j z (mate k dir) (date a u) := by
    have e := (j.stored W.fund parent parent.first le_rfl).trans rfl
    have m := parent.live _ ⟨le_rfl,parent.first⟩
    unfold claim member Stage.markAt
    unfold member at m
    unfold Stage.markAt at e addr
    rw [row] at m e
    exact ⟨m,by rw [←e]; exact addr⟩
  have i : SteadyBirth.inner j k dir := by
    cases dir
    · simp only [mate,Bool.false_eq_true,ite_false] at low
      change 0 < k; omega
    · simp only [mate,ite_true] at high
      change k < j.s.Q-1; omega
  rw [row] at gives shown
  have fresh := newborn (j.physical (atTime j.A.h (date a u)) (pt j z k) _ c.made) latent now.1
  have child (q : ℕ) (l : n+1 ≤ q) (h : q ≤ n+1+3*highN j.s) (e : q ≤ N) : claim j z k (date a q) :=
    W.lives k0 kQ (by omega) l (by omega) e now fresh.2
      (W.quiet_of (Window.wide j.s) (born_unforged W.fund R.born now.1) (by omega) (by omega))
  have run (q : ℕ) (l : n+1 ≤ q) (h : q ≤ n+1+3*highN j.s) (e : q ≤ N) :
      MemberRun j.A (pt j z k) (date a (n+1)) (date a q) :=
    W.run (by omega) (by omega) l e fun i x y => (child i x (by omega) (by omega)).1
  refine ⟨dir,low,high,fun h => Bool.false_ne_true (fresh.1.symm.trans h),fun q l h => ?_,donor,gives,?_,
    fun q l h e => ?_,child,fun q l h e => ?_,W.meets k0 kQ wN now hc i (by
      change siblings _ _ _; rw [near_mate]; exact kin)⟩
  · rcases Nat.lt_or_ge q u with b|b
    swap
    · intro x
      have := x.1
      unfold member at this gone
      rw [s.2.2.1 q b h] at this
      exact gone this
    have f := j.fresh_run W.fund F early (date_le.mpr wN) R
    intro x
    have half : j.A.h (pt j z k) (date a q+1/2) = j.A.h (pt j z k) (date a q) := by
      rw [floor_state]
      have : ⌊date a q+1/2⌋₊ = a+q := by
        refine (Nat.floor_eq_iff zero_le).mpr ⟨le_self_add,?_⟩
        exact add_lt_add_right (by norm_num : (1/2:Time) < 1) _
      rw [this]
      rfl
    refine f.dim (date a q+1/2) ?_ ?_ ?_
    · have : date a (n+1) ≤ date a q+2*((highN j.s:ℕ):Time) := by
        unfold date
        exact_mod_cast (by omega : a+(n+1) ≤ a+q+2*highN j.s)
      refine this.trans_lt ?_
      rw [add_right_comm]
      exact lt_add_of_pos_right _ (by norm_num)
    · refine lt_of_lt_of_le (add_lt_add_right (by norm_num : (1/2:Time) < 1) _) ?_
      unfold date
      exact_mod_cast (by omega : a+q+1 ≤ a+(n+1))
    · rw [half]
      refine j.ground.letters _ ?_
      rw [show (j.A.F (j.A.h (pt j z k) (date a q))).kind = .member from x.1]; trivial
  · rw [←j.fields.actor] at shown
    exact shown
  · have big : date a q < date a (n+1)+(Control.releaseDelay:Time)*j.A.M.P.lower := by
      have : 4*highN j.s ≤ Control.releaseDelay*lowN j.s := by
        have a1 := ratio j.s
        have a2 : 8 ≤ Control.releaseDelay := by decide
        nlinarith [Nat.mul_le_mul_right (lowN j.s) a2]
      have pos := lag_pos j.s
      have pos' := lag_high j.s
      change ((a+q:ℕ):Time) < ((a+(n+1):ℕ):Time)+(Control.releaseDelay:Time)*((lowN j.s:ℕ):Time)
      exact_mod_cast (by omega : a+q < a+(n+1)+Control.releaseDelay*lowN j.s)
    have := (run q l h e).grant j.clearClock (j.protocol W.fund) R.started R.born big
    rw [near_mate] at this
    unfold loadAt at this
    rw [row] at this
    exact this
  · refine LifeRules.calm (actualLives j) (j.protocol W.fund).ratio c.made latent (run q l (by omega) e) ?_
    change ((a+q:ℕ):Time) < ((a+(n+1):ℕ):Time)+2*((highN j.s:ℕ):Time)
    exact_mod_cast (by omega : a+q < a+(n+1)+2*highN j.s)

theorem donor_lives (late : highN j.s ≤ u) (B : Birth j z a N k u w dir) {n : ℕ} (l : u ≤ n) (h : n ≤ u+41*highN j.s) (e : n ≤ N) :
    claim j z (mate k dir) (date a n) := by
  refine W.lives B.low B.high late l h e B.donor ?_
    (W.quiet_of (Window.wide j.s) (Window.giver_order B.gives) (by omega) e)
  have : (j.fields.repair (j.A.h (pt j z (mate k dir)) (date a u))).dying.self = false := B.gives.2.2.2.2.2.2.1
  rw [←j.fields.actor]
  exact this

/-- The donor of a newborn of the class is in the class. -/
theorem donor_hue (late : highN j.s ≤ u) (wN : w ≤ N) (c : Call j z a k u w) (B : Birth j z a N k u w dir) (hc : κ w k) : κ u (mate k dir) := by
  have s := c.spread
  have uw := c.lt
  refine (W.same uw.le wN fun q x y => W.donor_lives late B x (by omega) (by omega)).mpr ?_
  have l := W.link wN B.meet
  cases dir
  · simp only [edge,mate,Bool.false_eq_true,ite_false] at l ⊢
    rw [show k-1+1 = k by ring] at l
    exact l.mpr hc
  · simp only [edge,mate,ite_true] at l ⊢
    exact l.mp hc

theorem donor_load (late : 50*highN j.s ≤ u) (wN : w ≤ N) (c : Call j z a k u w) (B : Birth j z a N k u w dir) (hd : κ u (mate k dir)) :
    ∀ n, u ≤ n → n ≤ w+2*highN j.s → n ≤ N → load j z a n (mate k dir) = load j z a u (mate k dir) := by
  have s := c.spread
  intro n l
  induction n, l using Nat.le_induction with
  | base => exact fun _ _ => rfl
  | succ n l ih =>
    intro h e
    have prev := ih (by omega) (by omega)
    by_cases st : j.A.h (pt j z (mate k dir)) (date a (n+1)) = j.A.h (pt j z (mate k dir)) (date a n)
    · rw [←prev]; unfold load loadAt; rw [st]
    have on0 := W.donor_lives (by omega) B l (by omega) (by omega)
    have on1 := W.donor_lives (by omega) B (n := n+1) (by omega) (by omega) e
    have low := B.low
    have high := B.high
    obtain ⟨r,C⟩ := W.call_of (k := mate k dir) (by omega) (by omega) (n := n) (by omega) e (next_date st) (.inl on0.1)
    have S := C.spread
    have rn := C.lt
    have same : j.A.h (pt j z (mate k dir)) (date a n) = j.A.h (pt j z (mate k dir)) (date a r) :=
      S.2.2.1 n (by omega) (by omega)
    have onr : claim j z (mate k dir) (date a r) := by
      have := on0
      unfold claim member Stage.markAt at this ⊢
      rwa [←same]
    have eqr : load j z a r (mate k dir) = load j z a u (mate k dir) := by
      rw [←prev]; unfold load loadAt; rw [same]
    by_contra ne
    obtain ⟨_,_,clean,_⟩ := C.release onr on1 (by rw [eqr]; exact ne)
    have hr : κ r (mate k dir) := by
      rcases le_total u r with x|x
      · exact (W.same x (by omega) fun q x' y' => W.donor_lives (by omega) B x' (by omega) (by omega)).mp hd
      · refine (W.same x (by omega) fun q x' y' => ?_).mpr hd
        have := onr
        unfold claim member Stage.markAt at this ⊢
        rwa [S.2.2.1 q x' (by omega)]
    have i : SteadyBirth.inner j (mate k dir) (!dir) := by
      have K := claim_range (B.child w le_rfl (by omega) (by omega))
      cases dir
      · simp only [SteadyBirth.inner,mate,Bool.not_false,ite_true,Bool.false_eq_true,ite_false]; omega
      · simp only [SteadyBirth.inner,mate,Bool.not_true,ite_true,Bool.false_eq_true,ite_false]; omega
    obtain ⟨hit,le⟩ := W.settled low high (by omega) onr hr i clean.1 clean.2
    have kid := (partner_of hit).2.1
    rw [mate_back] at kid le
    have rw' : w ≤ r := le_of_not_gt fun q => B.empty r (by omega) q kid
    rw [B.count r rw' (by omega) (by omega),eqr] at le
    omega

/-- **A donor of the class stays linked to its rear.** -/
theorem rear (k0 : 0 ≤ k) (kQ : k < j.s.Q) (late : 50*highN j.s ≤ u)
    (uN : u ≤ N) (on : claim j z k (date a u)) (hue : κ u k)
    (g : canGive (j.fields.repair (j.A.h (pt j z k) (date a u))) dir)
    (sign : (j.fields.repair (j.A.h (pt j z k) (date a u))).wish (!dir) = .member) :
    ∀ n, u ≤ n+highN j.s → n ≤ u+4*highN j.s → n ≤ N → touch j z a n (edge k dir) := by
  obtain ⟨v,c',C',cu,uc,same,on1,hv,i,hit1,calm1⟩ := W.rear_read k0 kQ (by omega) uN on hue g
  have s1 := C'.spread
  have sign' := sign
  rw [same] at sign'
  have g1 : canGive (j.fields.repair (j.A.h (pt j z k) (date a v))) dir :=
    past_giver (j.physical (atTime j.A.h (date a v)) (pt j z k) _ C'.made) (by
      have : (j.A.F (j.A.h (pt j z k) (date a u))).kind = .member := g.1
      rw [same] at this
      change (j.A.F (j.A.h (pt j z k) (date a c'))).kind ≠ .vac
      rw [this]; decide) dir sign'
  obtain ⟨v0,c0,C0,cv,vc,_,on0,hv0,_,hit,_⟩ := W.rear_read k0 kQ (n := v) (by omega) (by omega) on1 hv g1
  have s0 := C0.spread
  have H := lag_high j.s
  have slack := lag_slack j.s
  have ap := (W.apart (by omega) (by omega) C0 C' (by have := lag_pos j.s; omega) (by omega) (.inl on1.1)).2
  have e0 : 0 ≤ edge k dir ∧ edge k dir+1 < j.s.Q := by
    cases dir
    · change 0 < k at i; constructor <;> simp only [edge,Bool.false_eq_true,ite_false] <;> omega
    · change k < j.s.Q-1 at i; constructor <;> simp only [edge,ite_true] <;> omega
  have m0 : 0 ≤ mate k dir ∧ mate k dir < j.s.Q := by
    cases dir
    · simp only [edge,mate,Bool.false_eq_true,ite_false] at e0 ⊢; omega
    · simp only [edge,mate,ite_true] at e0 ⊢; omega
  have edges {m : ℕ} (mN : m ≤ N) (hm : κ m k) (t : touch j z a m (edge k dir)) : κ m (edge k dir) ∧ κ m (mate k dir) := by
    have l := W.link mN t
    cases dir
    · simp only [edge,mate,Bool.false_eq_true,ite_false] at l ⊢
      rw [show k-1+1 = k by ring] at l
      exact ⟨l.mpr hm,l.mpr hm⟩
    · simp only [edge,mate,ite_true] at l ⊢
      exact ⟨hm,l.mp hm⟩
  have q0 := edges (by omega) hv0 hit
  have q1 := edges (by omega) hv hit1
  obtain ⟨_,peer0,_⟩ := partner_of hit
  obtain ⟨_,peer1,_⟩ := partner_of hit1
  intro n l h nN
  have donor (r : ℕ) (x : v0 ≤ r) (y : r ≤ n ∨ r ≤ u) : claim j z k (date a r) := by
    rcases le_total r v with q|q
    · exact W.steady k0 kQ (by omega) (by omega) on0.1 on1 hv x q
    rcases le_total r u with q'|q'
    · exact W.steady k0 kQ (by omega) uN on1.1 on hue q q'
    · refine W.lives k0 kQ (by omega) q' (by omega) (by omega) on ?_
        (W.quiet_of (Window.wide j.s) (Window.giver_order g) (by omega) (by omega))
      have : (j.fields.repair (j.A.h (pt j z k) (date a u))).dying.self = false := g.2.2.2.2.2.2.1
      rw [←j.fields.actor]
      exact this
  have both (r : ℕ) (x : v0 ≤ r) (y : r ≤ n) (A : claim j z (mate k dir) (date a r)) :
      claim j z (edge k dir) (date a r) ∧ claim j z (edge k dir+1) (date a r) := by
    have B := donor r x (.inl y)
    cases dir
    · change claim j z (k-1) _ at A
      refine ⟨A,?_⟩
      change claim j z (k-1+1) _
      rwa [show k-1+1 = k by ring]
    · exact ⟨B,A⟩
  have upto (m : ℕ) (vm : v0 ≤ m) (mn : m ≤ n) (quiet : Quiet j z (mate k dir) a v m) :
      touch j z a m (edge k dir) := by
    have rear (r : ℕ) (x : v0 ≤ r) (y : r ≤ m) : claim j z (mate k dir) (date a r) := by
      rcases le_total r v with q|q
      · exact W.steady m0.1 m0.2 (by omega) (by omega) peer0.1 peer1 q1.2 x q
      · exact W.lives m0.1 m0.2 (by omega) q (by omega) (by omega) peer1 calm1
          fun r' w' p q' => quiet r' w' p (by omega)
    exact ⟨(both m vm mn (rear m vm le_rfl)).1,(both m vm mn (rear m vm le_rfl)).2,
      W.contact_lasts e0.1 e0.2 (n := v0) (by omega) (by omega) (by omega) (fun r x y => (both r x (by omega) (rear r x y)).1)
        (fun r x y => (both r x (by omega) (rear r x y)).2) q0.1 hit.2.2⟩
  refine upto n (by omega) le_rfl ?_
  by_contra bad
  unfold Quiet at bad
  push Not at bad
  have ex : ∃ w, ∃ r, v < w ∧ w ≤ n ∧ Call j z a (mate k dir) r w ∧
      ¬member j.A (pt j z (mate k dir)) (date a w) ∧ retires j z (mate k dir) (date a r) := by
    obtain ⟨r,w,a1,a2,a3,a4,a5⟩ := bad
    exact ⟨w,r,a1,a2,a3,a4,a5⟩
  obtain ⟨r,vw,wn,D,gone,ret⟩ := Nat.find_spec ex
  have least := fun m => Nat.find_min (H := ex) (m := m)
  generalize Nat.find ex = w at *
  have S := D.spread
  have G := lag_pos j.s
  have ap0 : v0 ≤ v := by omega
  obtain ⟨q,rq,vq,qw,qn⟩ : ∃ q, r ≤ q ∧ v0 ≤ q ∧ q < w ∧ q ≤ n := ⟨max r v0,by omega,by omega,by omega,by omega⟩
  have t := upto q vq (by omega) fun r' w' p q' c1 c2 c3 => least w' (by omega) ⟨r',p,by omega,c1,c2,c3⟩
  have off := W.off (n := r) (by omega) ret
  have same (m : ℕ) (x : r ≤ m) (y : m ≤ q) : claim j z (mate k dir) (date a m) := by
    have := S.2.2.1 m x (by omega)
    have o := ret.1
    unfold claim member Stage.markAt at o ⊢
    rwa [this]
  have off' : ¬κ q (mate k dir) := fun h => off ((W.same rq (by omega) same).mpr h)
  have no : ¬κ q k := by
    have l := W.link (n := q) (by omega) t
    cases dir
    · simp only [edge,mate,Bool.false_eq_true,ite_false] at l off'
      rw [show k-1+1 = k by ring] at l
      exact fun h => off' (l.mpr h)
    · simp only [edge,mate,ite_true] at l off'
      exact fun h => off' (l.mp h)
  rcases le_total q u with x|x
  · exact no ((W.same x uN fun m a b => donor m (by omega) (by omega)).mpr hue)
  · exact no ((W.same x (by omega) fun m a b => donor m (by omega) (by omega)).mp hue)

/-- **A donor of the class marks itself.** -/
theorem mark (late : 50*highN j.s ≤ u) (c' : Call j z a k u w)
    (B : Birth j z a N k u w dir) (hue : κ u (mate k dir))
    (pos : 0 < load j z a u (mate k dir)) (e : w+2*highN j.s ≤ N) : stamp j z a (w+2*highN j.s) (mate k dir) := by
  have s := c'.spread
  have uw := c'.lt
  have low := B.low
  have high := B.high
  have K := claim_range (B.child w le_rfl (by omega) (by omega))
  have G := lag_pos j.s
  have GH := lag_high j.s
  have onE := W.donor_lives (by omega) B (n := w+2*highN j.s) (by omega) (by omega) e
  obtain ⟨r,q,C,qe,eq,stay⟩ := W.last_call (k := mate k dir) (by omega) (by omega) (n := w+2*highN j.s) (by omega) e onE.1
  have S := C.spread
  have wr : w < r := by omega
  have donor := W.donor_lives (by omega) B (n := r) (by omega) (by omega) (by omega)
  have now := W.donor_lives (by omega) B (n := q) (by omega) (by omega) (by omega)
  have rear := W.rear low high late (by omega) B.donor hue B.gives B.sign r (by omega) (by omega) (by omega)
  have eK : 0 ≤ edge k dir ∧ edge k dir+1 < j.s.Q ∧ ∀ n, claim j z k (date a n) → claim j z (mate k dir) (date a n) →
      claim j z (edge k dir) (date a n) ∧ claim j z (edge k dir+1) (date a n) := by
    cases dir
    · simp only [edge,mate,Bool.false_eq_true,ite_false] at low ⊢
      exact ⟨low,by omega,fun n x y => ⟨y,by rwa [show k-1+1 = k by ring]⟩⟩
    · simp only [edge,mate,ite_true] at high ⊢
      exact ⟨K.1,high,fun n x y => ⟨x,y⟩⟩
  have pair (n : ℕ) (x : w ≤ n) (y : n ≤ r) := eK.2.2 n (B.child n x (by omega) (by omega))
    (W.donor_lives (by omega) B (n := n) (by omega) (by omega) (by omega))
  have hE : κ w (edge k dir) := by
    have h := (W.same uw.le (by omega) fun q x y => W.donor_lives (by omega) B x (by omega) (by omega)).mp hue
    have l := W.link (by omega) B.meet
    cases dir
    · simpa only [edge,mate,Bool.false_eq_true,ite_false] using h
    · simp only [edge,mate,ite_true] at l h ⊢
      exact l.mpr h
  have link : touch j z a r (edge k dir) := ⟨(pair r wr.le le_rfl).1,(pair r wr.le le_rfl).2,
    W.contact_lasts eK.1 eK.2.1 (n := w) (by omega) wr.le (by omega) (fun n x y => (pair n x y).1)
      (fun n x y => (pair n x y).2) hE B.meet.2.2⟩
  have cov : ¬anyExposed (ear j z a r (mate k dir)) := by
    refine W.covered low high (by omega) donor fun side _ => ?_
    by_cases x : side = dir
    · rwa [x]
    · rw [show side = !dir by cases side <;> cases dir <;> simp_all,edge_back]
      exact link
  have link' : touch j z a r (edge (mate k dir) (!dir)) := by rwa [edge_back]
  obtain ⟨_,b,hit⟩ := partner_of link'
  have adj := raw_contact donor.1 (by rw [near_mate]; exact b.1)
    (W.guards (by omega) (by omega) (date_le.mpr (Nat.zero_le _)) (date_le.mpr (by omega))) hit
  have site : (Gap15.Fields.nearby (A := j.A) (pt j z (mate k dir)) (date a r)).side (!dir) =
      j.A.h (pt j z k) (date a r) := by
    have := Gap15.contactSite (A := j.A) adj.1
    rwa [near_mate,mate_back] at this
  have quick : quickMark (ear j z a r (mate k dir)) (j.fields.delay (j.A.h (pt j z (mate k dir)) (date a r))) := by
    have L := W.donor_load late (by omega) c' B hue r (by omega) (by omega) (by omega)
    have L' := B.count r wr.le (by omega) (by omega)
    refine ⟨⟨!dir,?_,?_,?_⟩,.inl ?_⟩
    · intro h
      have h := h.2
      change endCell (!dir) (j.fields.repair (j.A.h (pt j z (mate k dir)) (date a r))).toActor.toHead at h
      rw [j.fields.actor] at h
      refine (end_iff donor low high).mp h ?_
      cases dir
      · simp only [SteadyBirth.inner,mate,Bool.not_false,ite_true,Bool.false_eq_true,ite_false]; omega
      · simp only [SteadyBirth.inner,mate,Bool.not_true,ite_true,Bool.false_eq_true,ite_false]; omega
    · change load j z a r (mate k dir) < (j.fields.repair ((Gap15.Fields.nearby (A := j.A) _ _).side (!dir))).healing.val
      rw [site]
      change _ < load j z a r k
      omega
    · change (j.fields.repair ((Gap15.Fields.nearby (A := j.A) _ _).side (!dir))).toActor.dying.self = false
      rw [site,j.fields.actor]
      exact B.calm r wr.le (by omega) (by omega)
    · change 0 < load j z a r (mate k dir)
      omega
  have st := congrArg (fun x => x.2.1) (C.step donor now)
  change (Gap15.repairControl _ _).2.1 = markAt j.fields (pt j z (mate k dir)) (date a q) at st
  rw [Gap15.fast_mark _ _ cov quick] at st
  unfold stamp markAt
  rw [stay _ qe le_rfl]
  exact st.symm

end Tint
end
end Gacs.Paper.SteadyBirth
