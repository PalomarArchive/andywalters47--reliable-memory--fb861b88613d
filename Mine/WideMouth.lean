module

public import Mine.WideFace
public import Mine.WideRefill
public import Mine.WideClean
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

/-! Both tests at the two faces of an opening, for the actual machine. One thing about
the damage is left: a refill that a lip reads while it is not dying keeps its link. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Chain Gap15 LipCount
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {i k : ℕ}
  {v a b t u w X T : Time} {r : Rims j.s}

/-- A pitch that is linked to a lip, carries more load than the lip and is not dying at that moment keeps
the link up to T, as long as the outside stands. A refill that is already dying may be lost. -/
def liveFaces (e : j.RecoveryWindow) (r : Rims j.s) (a T : Time) : Prop :=
  ∀ k dir, mouth (j:=j) r k dir → ∀ s, a ≤ s+3*j.s.high → s ≤ T →
    j.contact (Nineteen.place j.s e.y k) dir s →
    loadAt j.fields ⟨Nineteen.place j.s e.y k,s⟩ <
      loadAt j.fields ⟨near j.A (Nineteen.place j.s e.y k) dir,s⟩ →
    (j.fields.repair (j.h (near j.A (Nineteen.place j.s e.y k) dir) s)).dying.self = false →
    ∀ t ∈ Set.Icc s T, e.planted r a t → j.contact (Nineteen.place j.s e.y k) dir t

/-- The same as a statement about losses: such a pitch is a refill and stays a member. -/
def liveKept (e : j.RecoveryWindow) (r : Rims j.s) (a T : Time) : Prop :=
  ∀ k dir, mouth (j:=j) r k dir → ∀ s, a ≤ s+3*j.s.high → s ≤ T →
    j.contact (Nineteen.place j.s e.y k) dir s →
    loadAt j.fields ⟨Nineteen.place j.s e.y k,s⟩ <
      loadAt j.fields ⟨near j.A (Nineteen.place j.s e.y k) dir,s⟩ →
    (j.fields.repair (j.h (near j.A (Nineteen.place j.s e.y k) dir) s)).dying.self = false →
    ∀ t ∈ Set.Icc s T, e.planted r a t → ∃ c, a+2*j.s.high ≤ c ∧ c ≤ s ∧
      j.FreshRun (near j.A (Nineteen.place j.s e.y k) dir) c ∧
      MemberRun j.A (near j.A (Nineteen.place j.s e.y k) dir) c t

theorem Urgent.live_of_kept (q : e.Urgent i v a b) (f : funded j.s) (cover : e.contained r)
    (stop : T ≤ e.v) (kept : e.liveKept r a T) : e.liveFaces r a T := by
  intro k dir edge s date sT meet more alive t later seen
  obtain ⟨c,ac,cs,fresh,col⟩ := kept k dir edge s date sT meet more alive t later seen
  have as : a ≤ s := (le_self_add.trans ac).trans cs
  have lip := q.standing cover edge.protected.1 ⟨as.trans later.1,later.2.trans stop⟩ seen
  have back : near j.A (near j.A (Nineteen.place j.s e.y k) dir) (!dir) = Nineteen.place j.s e.y k :=
    opposite_pitch j _ dir
  exact opposite_contact.mp (grant_lock f col (t:=a) (by rw [back]; exact lip) fresh
    (.inl ac) cs as later.1 (opposite_contact.mpr meet))

/-- A covered read of a live higher load, at a member with an unloaded linked side, is a link on the
other side to a higher load that is not dying. -/
theorem live_front {x : ℤ} {dir : Bool} (run : MemberRun j.A x a t)
    (date : w ∈ Set.Icc a t) (inner : ∀ s, ¬endCell s (j.markAt x w).toHead)
    (shut : ¬anyExposed (readAt j.fields x w)) (high : higherLive (readAt j.fields x w))
    (rear : loadAt j.fields ⟨near j.A x (!dir),w⟩ = 0) :
    j.contact x dir w ∧ loadAt j.fields ⟨x,w⟩ < loadAt j.fields ⟨near j.A x dir,w⟩ ∧
      (j.fields.repair (j.h (near j.A x dir) w)).dying.self = false := by
  have m : (j.A.F (j.A.h x w)).kind = .member := run.live w date
  have pair (s) : paired (repairCells (readAt j.fields x w)) s := by
    by_contra no
    exact shut ⟨s,(member_exposed _ _ m).mpr ⟨no,inner s⟩⟩
  have link (s) : j.contact x s w := read_link (pair s)
  have port (s) : (readAt j.fields x w).side s = j.fields.repair (j.A.h (near j.A x s) w) := by
    have addr : (Gap15.Fields.nearby (A:=j.A) x w).adjacent s = true := (pair s).1
    change j.fields.repair ((Gap15.Fields.nearby (A:=j.A) x w).side s) = _
    rw [Gap15.contactSite (A:=j.A) addr]
  obtain ⟨s,_,more,fresh⟩ := high
  rw [port s] at more fresh
  change loadAt j.fields ⟨x,w⟩ < loadAt j.fields ⟨near j.A x s,w⟩ at more
  by_cases eq : s = dir
  · subst eq
    exact ⟨link s,more,fresh⟩
  have ne : s = !dir := by cases s <;> cases dir <;> simp_all
  rw [ne,rear] at more
  omega

namespace Urgent
variable (q : e.Urgent i v a b)
include q

/-- A marked lip is linked to the pitch beside it. -/
theorem marked_live {dir : Bool} (f : funded j.s) (cover : e.contained r) (c : Calendar e v b X)
    (wide : 900000000000 ≤ j.s.Q) (edge : mouth (j:=j) r k dir)
    (live : e.liveFaces r a T) (Xu : X ≤ u) (uT : u ≤ T)
    (short : T ≤ v+60000000*j.s.high) (span : T ≤ X+((1549000:ℕ):Time)*j.s.high)
    (seen : e.planted r a u)
    (hot : (j.fields.repair (j.h (Nineteen.place j.s e.y k) u)).decaying = true) :
    j.contact (Nineteen.place j.s e.y k) dir u := by
  let y := Nineteen.place j.s e.y k
  have H := high_pos j
  have last : u ≤ v+60000000*j.s.high := uT.trans short
  have ext := edge.protected.1
  have two : 2*j.s.high ≤ X := (mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans c.old
  have eq : X-2*j.s.high+2*j.s.high = X := tsub_add_cancel_of_le two
  have back {t : Time} (ht : X-2*j.s.high ≤ t) : X ≤ t+2*j.s.high := eq.ge.trans (add_le_add_left ht _)
  have order : X-2*j.s.high ≤ u := tsub_le_self.trans Xu
  have kept (n) (fl : flank (j:=j) r n) (t) (ht : t ∈ Set.Icc (X-2*j.s.high) u) : Kept e n t :=
    q.kept f cover c last seen fl (back ht.1) ht.2
  have col (n) (fl : flank (j:=j) r n) : MemberRun j.A (baseAt j.A e.y n) (X-2*j.s.high) u :=
    ⟨j.ground,order,fun t ht => (kept n fl t ht).live,fun t ht => (kept n fl t ht).test⟩
  have run := col k ext
  have here : X ∈ Set.Icc (X-2*j.s.high) u := ⟨tsub_le_self,Xu⟩
  have late : MemberRun j.A y X u := run.during here.1 here.2 le_rfl
  obtain ⟨load,old,timer⟩ := q.tidy f c wide ext.1 (t:=X) le_self_add le_rfl
  have dry : ∀ w ∈ Set.Icc X u, ¬((j.fields.repair (j.h y w)).doomed = true ∧
      j.s.U-2*j.s.Q < (j.fields.repair (j.h y w)).age.val) := fun w h bad => by
    exact Kept.dry (kept k ext w ⟨here.1.trans h.1,h.2⟩) bad
  by_contra apart
  obtain ⟨s,z,hit,when₀,shut,high⟩ : ∃ s z, PhysicalRead j.A y s z ∧ z ∈ Set.Ioc X u ∧
      ¬anyExposed (readAt j.fields y s) ∧ higherLive (readAt j.fields y s) := by
    by_contra! calm
    have zero (w) (hw : w ∈ Set.Icc X u) : (j.fields.repair (j.h y w)).healing.val < healSpan := by
      have down := (late.until hw.1 hw.2).falls j.clearClock
      change (j.fields.repair (j.h y w)).healing.val ≤ (j.fields.repair (j.h y X)).healing.val at down
      have : (j.fields.repair (j.h y X)).healing.val = 0 := load
      unfold healSpan
      omega
    have cold := refill_second late (uT.trans span) zero old timer dry
      (fun s z hit h shut quick => calm s z hit h shut quick.1)
    exact Bool.noConfusion (cold.symm.trans hot)
  have Xs : X ≤ s+j.s.high := (when₀.1.trans hit.short).le
  have first : X-2*j.s.high ≤ s := by
    rw [tsub_le_iff_right]
    exact Xs.trans (add_le_add_right (le_mul_of_one_le_left zero_le (by norm_num)) s)
  have su : s ≤ u := hit.before.le.trans when₀.2
  have on : s ∈ Set.Icc (X-2*j.s.high) u := ⟨first,su⟩
  have as : a ≤ s+3*j.s.high := by
    have near := congrArg NNReal.toReal q.land.near
    have near' := c.seen
    have pick := c.land
    rcases eq_or_lt_of_le q.land.starts with h|h
    · have h := congrArg NNReal.toReal h
      rw [←NNReal.coe_le_coe] at Xs near' ⊢; rw [←NNReal.coe_lt_coe] at H
      push_cast at *; linarith
    have h := pick h
    rw [←NNReal.coe_le_coe] at Xs h ⊢; rw [←NNReal.coe_lt_coe] at H
    push_cast at *; linarith
  obtain ⟨n,out,at'⟩ := behind_lip (e:=e) edge
  have free : loadAt j.fields ⟨near j.A y (!dir),s⟩ = 0 := by
    have zero := (q.tidy f c wide out.1 (t:=X-2*j.s.high) eq.ge tsub_le_self).1
    have down := ((col n out).until on.1 on.2).falls j.clearClock
    rw [at']
    exact Nat.eq_zero_of_le_zero (down.trans zero.le)
  have inner : ∀ s', ¬endCell s' (j.markAt y s).toHead := by
    intro s'
    have id := (kept k ext s on).seat
    have on' : k < (p.lev j.n).Q := ext.1
    have l := edge.1
    have h : r.R+45 ≤ (p.lev j.n).Q := edge.2.1
    have at'' := edge.2.2
    have cut := r.le
    unfold endCell index
    change ¬(((plate j e.y s k).addr.val) % _ = _)
    rw [id,Int.emod_eq_of_lt (Int.natCast_nonneg k) (by omega)]
    cases s' <;> cases dir <;> simp only [endAddr,Bool.false_eq_true,ite_false,ite_true] at at'' ⊢ <;> omega
  have link := live_front (dir:=dir) run on inner shut high free
  exact apart (live k dir edge s as (su.trans uT) link.1 link.2.1 link.2.2 u ⟨su,uT⟩ seen)

/-- Both tests at the two faces, for any width, up to any date T within 1,549,000 dwells of the strike. -/
theorem mouth_live (f : funded j.s) (cover : e.contained r) (gap : r.L+1 ≤ r.R)
    (l : 130 ≤ r.L) (h : r.R+130 ≤ j.s.Q) (late : 300000000002*j.s.high < b)
    (wide : 900000000000 ≤ j.s.Q) (live : e.liveFaces r a T)
    (short : T ≤ v+60000000*j.s.high) (span : T ≤ v+1529000*j.s.high) :
    e.safeMouth r v a b T := by
  intro k dir edge u w bw wT act seen
  let y := Nineteen.place j.s e.y k
  have H := high_pos j
  have ext := edge.protected.1
  have ab : a ≤ b := le_self_add.trans q.land.near.le
  have uT : u ≤ T := act.before.le.trans wT
  have stop : T ≤ e.v := short.trans q.room.le
  have au : a ≤ u := by
    have h : a+j.s.high < u+j.s.high := by
      refine lt_of_le_of_lt ?_ (bw.trans act.short)
      rw [←q.land.near,two_mul]
      exact add_le_add_right le_self_add _
    exact (lt_of_add_lt_add_right h).le
  have run := q.standing cover ext ⟨au,uT.trans stop⟩ seen
  constructor
  · intro start sync paid
    exact q.face_age f cover gap l h late edge au (uT.trans short) seen start sync paid
  intro far dying one hot bare
  obtain ⟨X,c⟩ := q.calendar late
  have Xu : X ≤ u := by
    have h : v+j.s.high < u+j.s.high := by
      refine lt_of_le_of_lt (add_le_add_right ?_ v) (far.trans act.short)
      exact le_mul_of_one_le_left zero_le (by norm_num)
    exact c.before.le.trans (lt_of_add_lt_add_right h).le
  have span' : T ≤ X+((1549000:ℕ):Time)*j.s.high := by
    have near := c.close
    rw [←NNReal.coe_le_coe] at span near ⊢; rw [←NNReal.coe_lt_coe] at H
    push_cast at *; linarith
  have link := q.marked_live f cover c wide edge live Xu uT short span' seen hot
  have pair := (actual_pair (portal:=j.portal) (fun _ => rfl) j.ground
    (run.tests u ⟨au,le_rfl⟩) link).1
  exact bare.2.1 ⟨pair.1,pair.2⟩

/-- The outside stands up to T. -/
theorem planted_live (f : funded j.s) (lane : e.Lane r) (gap : r.L+1 ≤ r.R)
    (l : 130 ≤ r.L) (h : r.R+130 ≤ j.s.Q) (late : 300000000002*j.s.high < b)
    (wide : 900000000000 ≤ j.s.Q) (live : e.liveFaces r a T)
    (span : T ≤ v+1529000*j.s.high) : e.planted r a T := by
  have short : T ≤ v+60000000*j.s.high :=
    span.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) v)
  exact through_slots q f lane short (q.mouth_live f lane.cover gap l h late wide live short span)
end Urgent
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.planted_live
