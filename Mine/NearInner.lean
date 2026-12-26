module

public import Mine.NearForeign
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

/-! The other side of a foreign colony. A member on the inner side of its own centre needs a neighbour one pitch
further in within 3.3 million dwells, by the free-face bound, or was itself granted from there. Walking back in
time this way reaches the pitch that conflicts with our end, where `near_exclude` applies. Only dates are used,
no settled wait. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
variable {s : Level} {S D : Type} {A : Scene s S D} {p : Gap15.Fields A} {a t : Time} {x o : ℤ} {dir : Bool}

/-- A member one free-face budget old had a member of its colony one pitch closer to the centre. -/
theorem near_inward_step (d : Protocol p) (law : p.writes) (orders : germOrders A)
    (col : Column A x a t) (col' : Column A (Gap15.near A x dir) a t)
    (see : ∀ z ∈ Set.Icc a t, viewed A x z) (see' : ∀ z ∈ Set.Icc a t, viewed A (Gap15.near A x dir) z)
    (older : ∀ z ∈ Set.Icc (a+2*s.high) t, Twelve.colony x (atCell A ⟨x,z⟩).toHead = o →
      ¬Mature (atCell A ⟨x,z⟩) (15000000*s.Q))
    (older' : ∀ z ∈ Set.Icc (a+2*s.high) t,
      Twelve.colony (Gap15.near A x dir) (atCell A ⟨Gap15.near A x dir,z⟩).toHead = o →
      ¬Mature (atCell A ⟨Gap15.near A x dir,z⟩) (15000000*s.Q))
    (mem : belonging A o x t)
    (way : if dir then addrAt A ⟨x,t⟩+22 ≤ center s else center s+22 ≤ addrAt A ⟨x,t⟩)
    (short : t ≤ a+reachSpan s) (room : a+3205700*s.high ≤ t) :
    ∃ z, a < z ∧ z ≤ t ∧ belonging A o (Gap15.near A x dir) z := by
  have pos : 0 < s.high := (limits s).2.2.1.trans_le (limits s).2.2.2.1
  have start : beginRim s a ≤ t :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans room
  have e : a ≤ startRim s a := le_self_add
  have scan : Column A x (startRim s a) t :=
    {col with ready := col.ready.trans e, check := fun _ h => col.check _ ⟨e.trans_lt h.1,h.2⟩, other := fun side _ h => col.other side _ ⟨e.trans h.1,h.2⟩}
  have width := col.width
  have scale : (s.B:ℤ) ≠ 0 := by exact_mod_cast (limits s).2.1.ne'
  have inside : innerAddr s (addrAt A ⟨x,t⟩) := by
    have old : a+A.M.P.upper < t := by
      rw [col.high]
      exact (warmRim s a).1.trans ((geared s a).trans_le start)
    have ok := col.legal d.table old (by rw [mem.2]; trivial) (see t ⟨le_self_add.trans old.le,le_rfl⟩)
    exact (inner_iff 0 _).mp ((placed 0 _ ok).1 mem.2)
  have spot : x = o+addrAt A ⟨x,t⟩*s.B := sub_eq_iff_eq_add.mp mem.1
  by_cases whole : Column.unbroken A x (startRim s a) t
  swap
  · have lim : t ≤ startRim s a+attribSpan s :=
      short.trans (add_le_add le_self_add (le_self_add.trans (inside_full s)))
    obtain ⟨u,v,k,birth⟩ := scan.broken d.table orders (within_J lim) (by
      have prior := d.table.budget.cover
      unfold lossJ at prior
      omega) mem whole
    have parent := birth.parent d.table scan
    have z := (birth.grant.issued (birth.kept v ⟨le_rfl,birth.latest⟩).2 d.heal).2.2.1.2.2.1
    change directionOK k (p.repair _).toActor.toCell at z
    rw [p.actor] at z
    have q : (A.F (A.h (Gap15.near A x k) u)).addr.val = addrAt A ⟨x,t⟩+sign k :=
      matchPitch (c:=atCell A ⟨Gap15.near A x k,u⟩) spot parent.1 (sign k) (by
      unfold Gap15.near
      rw [width]
      cases k <;> simp [Ten.shift,sign,sub_eq_add_neg])
    have same : k = dir := by
      unfold directionOK towards at z
      rw [q] at z
      cases dir <;> cases k <;> simp [sign,delta,abs_le] at z way ⊢ <;> omega
    subst k
    exact ⟨u,e.trans_lt birth.first,birth.prior.le.trans birth.latest,parent⟩
  have held (u) (hu : u ∈ Set.Icc (beginRim s a) t) : belonging A o x u := by
    have h := initial_segment scan d.table whole mem ((warmRim s a).2.trans_le hu.1) hu.2
    have before := ((warmRim s a).1.trans (geared s a)).trans_le hu.1
    have au := le_self_add.trans before.le
    have seen := see u ⟨au,hu.2⟩
    have seen' := see t ⟨au.trans hu.2,le_rfl⟩
    rw [←col.high] at before
    by_cases m : (atCell A ⟨x,u⟩).kind = .member
    · exact (h.current col d.table before le_rfl seen' seen m).1
    obtain ⟨hold⟩ := h.history col before le_rfl seen short
    have old := hold.old d.table m mem.2
    exact (older u ⟨(geared s a).le.trans hu.1,hu.2⟩ (h.colony col d.table before le_rfl seen')
      ⟨h.2.2 _ ⟨le_rfl,hu.2⟩,m,old.trans (Nat.add_le_add_left hold.charges _)⟩).elim
  have edge (u) (hu : u ∈ Set.Icc (beginRim s a) t) : ¬endCell dir (atCell A ⟨x,u⟩).toHead := by
    have q := matchPitch (c:=atCell A ⟨x,u⟩) spot (held u hu).1 0 (by ring)
    unfold endCell index
    rw [q,add_zero,Int.emod_eq_of_lt inside.1 inside.2]
    unfold innerAddr at inside
    cases dir <;> simp [endAddr,center] at way ⊢ <;> omega
  by_cases free : ∀ u ∈ Set.Icc (beginRim s a) t, freeFace A x dir u
  · have run : p.Open x (beginRim s a) t := freeChecks col.ground law col.high
      (fun u hu => (see u ⟨le_self_add.trans hu.1,hu.2⟩ u le_rfl
        (lt_add_of_pos_right _ (by rw [col.high]; exact pos))).2) free
    have bound := freeBound run
    have cost : outCost+returnCost = 3205688 := by decide
    rw [cost] at bound
    have less : beginRim s a+((3205688:ℕ):Time)*s.high < a+3205700*s.high := by
      unfold beginRim
      rw [add_assoc,←add_mul]
      exact add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num) pos) _
    exact ((bound.trans_lt less).not_ge room).elim
  push Not at free
  obtain ⟨u,hu,bad⟩ := free
  have here := held u hu
  have bond : siblings (atCell A ⟨x,u⟩) (atCell A ⟨Gap15.near A x dir,u⟩) dir := by
    by_contra no
    exact bad ⟨here.2,edge u hu,no⟩
  have hot := (geared s a).trans_le hu.1
  have late := (warmRim s a).1.trans hot
  have low : a ≤ u := le_self_add.trans late.le
  have adj := col.legal d.table (by rw [col.high]; exact late) bond.1 (see u ⟨low,hu.2⟩)
  have peer := col'.legal d.table (by rw [col'.high]; exact late) bond.2.1 (see' u ⟨low,hu.2⟩)
  have eq := (same_colony bond).mpr (edge u hu)
  have site : Gap15.near A x dir = neighborSite s x dir := by
    rw [Gap15.near,width]
    cases dir <;> simp [Ten.shift,neighborSite,sign,sub_eq_add_neg]
  have aligned : Twelve.colony (Gap15.near A x dir) (atCell A ⟨Gap15.near A x dir,u⟩).toHead = o := by
    refine Eq.trans ?_ (((placed _ _ adj).1 here.2).trans here.1)
    have h := (adjacent_colony x _ _ _).mpr eq
    rw [←site] at h
    exact h.symm
  have good := (crossing_peer here.2 adj peer (edge u hu) bond).resolve_right
    (older' u ⟨hot.le,hu.2⟩ aligned)
  exact ⟨u,(lt_add_of_pos_right _ (mul_pos (by norm_num) pos)).trans_le hot.le,hu.2,
    ((placed _ _ peer).1 good).symm.trans aligned,good⟩
end
end Gacs.Paper.Seventeen.Locus

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Seventeen.Locus Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {a b c t u v w : Time} {i k : ℕ} {x : ℤ}

/-- Our row stamped at b was already keeping every conflicting pitch empty at some date long before. -/
theorem Urgent.near_absent (q : e.Urgent k v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) {c : Bool} {O : ℤ} {n : ℕ} (diff : e.y ≠ O)
    (near : |Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)-Nineteen.place j.s O n| < (j.s.B:ℤ)) :
    ∃ w u, b = w+300000000000*j.s.high ∧ 2*j.s.high ≤ w ∧ w+j.s.high < u ∧
      u+170000*j.s.high ≤ w+5000000000*j.s.high ∧ ¬atIndex j.r j.h O n u := by
  have size := q.core.size
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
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
  have on : (if c then 0 else j.s.Q-1) < j.s.Q := by split <;> omega
  have one := near_own f size q.first q.hit eq.symm warm q.land.starts stop
    (q.land.choice.imp_right le_of_eq) row c
  have old : w+j.s.high < w+2*j.s.high := by rw [two_mul]; exact add_lt_add_right (lt_add_of_pos_right _ pos) _
  refine ⟨w,?_⟩
  by_cases here : atIndex j.r j.h e.y (if c then 0 else j.s.Q-1) (w+2*j.s.high)
  · refine ⟨w+2*j.s.high,eq,warm,old,?_,clash j.ok.1.1 diff near here⟩
    rw [add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have early : w+2*j.s.high+170000*j.s.high+4000000000*j.s.high ≤ w+30000000000*j.s.high := by
    rw [show w+2*j.s.high+170000*j.s.high+4000000000*j.s.high = w+4000170002*j.s.high by ring]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  obtain ⟨z,zl,mz,sl⟩ := one _ old (le_self_add.trans early) here
  obtain ⟨y,yl,yh,m⟩ := Slices.earlier sl (j.slice_bound f) mz le_rfl (early.trans zl)
  refine ⟨y,eq,warm,(old.trans_le le_self_add).trans yl,?_,
    clash j.ok.1.1 diff near (present_member (c:=j.c) (M:=j.M) rfl m j.ground on)⟩
  refine (add_le_add_left yh _).trans ?_
  rw [show w+2*j.s.high+170000*j.s.high+4000000000*j.s.high+170000*j.s.high = w+4000340002*j.s.high by ring]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _

/-- A member on the inner side of its centre walks inward to the pitch in conflict. -/
theorem near_walk (f : funded j.s) {O : ℤ} {n : ℕ} {dir : Bool} {T : Time} (on : n < j.s.Q)
    (eq : b = w+300000000000*j.s.high) (warm : 2*j.s.high ≤ w) (past : w+j.s.high < u)
    (wait : u+170000*j.s.high ≤ w+5000000000*j.s.high) (prior : ¬atIndex j.r j.h O n u)
    (reach : T ≤ w+reachSpan j.s)
    (pre : ∀ z, 25*|z-Nineteen.place j.s O n| ≤ (j.s.next.B:ℤ) → Quiet j.s j.L j.h z w (w+299999999997*j.s.high))
    (calm : ∀ l : ℕ, l ≤ 224 → Quiet j.s j.L j.h (O+((n:ℤ)-(l:ℤ)*sign dir)*j.s.B) w T)
    (edge : if dir then (n:ℤ)+200 ≤ center j.s else center j.s+200 ≤ (n:ℤ)) (size : 100000000000 ≤ j.s.Q) :
    ∀ m : ℕ, m ≤ 224 → ∀ t ≤ T, belonging j.A O (O+((n:ℤ)-(m:ℤ)*sign dir)*j.s.B) t →
      b+(m:Time)*(3205700*j.s.high) ≤ t+100000000000*j.s.high →
      ∃ z ≤ t, b ≤ z+100000000000*j.s.high ∧ belonging j.A O (Nineteen.place j.s O n) z := by
  intro m
  induction m with
  | zero =>
    intro _ t _ mem lo
    refine ⟨t,le_rfl,by simpa using lo,?_⟩
    simpa [Nineteen.place] using mem
  | succ m ih =>
    intro small t ht mem lo
    have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
    have cost : w+5000000000*j.s.high+3205700*j.s.high ≤ t := by
      refine le_of_add_le_add_right (a:=100000000000*j.s.high) (le_trans ?_ ((le_self_add).trans lo))
      rw [eq,show w+5000000000*j.s.high+3205700*j.s.high+100000000000*j.s.high = w+105003205700*j.s.high by ring]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
    obtain ⟨g,hg⟩ := exists_add_of_le (le_add_self.trans cost)
    rw [add_comm] at hg
    have low : w+5000000000*j.s.high ≤ g := by rw [hg] at cost; exact le_of_add_le_add_right cost
    have wg : w ≤ g := le_self_add.trans low
    have gt : g ≤ t := le_self_add.trans hg.ge
    let x := O+((n:ℤ)-((m+1:ℕ):ℤ)*sign dir)*j.s.B
    have next : Gap15.near j.A x dir = O+((n:ℤ)-(m:ℤ)*sign dir)*j.s.B := by
      unfold Gap15.near
      change Ten.shift x dir j.s.B = _
      unfold x
      push_cast
      cases dir <;> simp [Ten.shift,sign] <;> ring
    have seen (l : ℕ) (hl : l ≤ 224) (z : Time) (hz : z ≤ t) :
        Quiet j.s j.L j.h (O+((n:ℤ)-(l:ℤ)*sign dir)*j.s.B) w z := (calm l hl).inside le_rfl (hz.trans ht)
    have old (l : ℕ) (hl : l ≤ 224) : ∀ z ∈ Set.Icc (g+2*j.s.high) t,
        Twelve.colony (O+((n:ℤ)-(l:ℤ)*sign dir)*j.s.B)
          (atCell j.A ⟨O+((n:ℤ)-(l:ℤ)*sign dir)*j.s.B,z⟩).toHead = O →
        ¬Mature (atCell j.A ⟨O+((n:ℤ)-(l:ℤ)*sign dir)*j.s.B,z⟩) (15000000*j.s.Q) := by
      intro z hz
      refine j.quiet_old f (seen l hl z hz.2) warm ((hz.2.trans ht).trans reach) (c:=w+299999999997*j.s.high)
        ?_ pre on ?_ past ?_ prior
      · unfold Locus.reachSpan
        refine add_le_add_right (mul_le_mul_of_nonneg_right ?_ zero_le) _
        exact_mod_cast (show 299999999997 ≤ 10000000*j.s.Q by omega)
      · unfold Nineteen.place
        rw [show O+((n:ℤ)-(l:ℤ)*sign dir)*(j.s.B:ℤ)-(O+(n:ℤ)*j.s.B) = -((l:ℤ)*sign dir*j.s.B) by ring,abs_neg,
          abs_mul,abs_mul,show |sign dir| = 1 by cases dir <;> simp [sign],mul_one,Nat.abs_cast,Nat.abs_cast]
        exact mul_le_mul_of_nonneg_right (by omega) (by simp)
      refine wait.trans (le_min (low.trans (le_self_add.trans hz.1)) ?_)
      exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
    have quiet (l : ℕ) (hl : l ≤ 224) := Quiet.inside (seen l hl t le_rfl) wg le_rfl
    have ready := warm.trans wg
    have spot : addrAt j.A ⟨x,t⟩ = (n:ℤ)-((m+1:ℕ):ℤ)*sign dir :=
      (matchPitch (c:=atCell j.A ⟨x,t⟩) (y:=x) (o:=O) rfl mem.1 0 (by ring)).trans (add_zero _)
    obtain ⟨z,zl,zh,got⟩ := near_inward_step (dir:=dir) (o:=O) (x:=x) (a:=g) (t:=t) (j.protocol f) j.writes j.orders
      (j.quiet_column (quiet (m+1) small) ready)
      (by rw [next]; exact j.quiet_column (quiet m (by omega)) ready)
      (fun z hz => j.quiet_see (quiet (m+1) small) ready hz.1 hz.2)
      (by rw [next]; exact fun z hz => j.quiet_see (quiet m (by omega)) ready hz.1 hz.2)
      (old (m+1) small) (by rw [next]; exact old m (by omega)) mem
      (by
        change if dir then addrAt j.A ⟨x,t⟩+22 ≤ center j.s else center j.s+22 ≤ addrAt j.A ⟨x,t⟩
        rw [spot]
        cases dir <;> simp only [sign,Bool.false_eq_true,ite_true,ite_false] at edge ⊢ <;> omega)
      ((ht.trans reach).trans (add_le_add_left wg _)) hg.ge
    rw [next] at got
    obtain ⟨y,yz,late,last⟩ := ih (by omega) z (zh.trans ht) got (by
      refine le_of_add_le_add_right (a:=3205700*j.s.high) ?_
      calc b+(m:Time)*(3205700*j.s.high)+3205700*j.s.high = b+((m+1:ℕ):Time)*(3205700*j.s.high) := by push_cast; ring
        _ ≤ t+100000000000*j.s.high := lo
        _ = g+100000000000*j.s.high+3205700*j.s.high := by rw [hg]; ring
        _ ≤ z+100000000000*j.s.high+3205700*j.s.high := by gcongr)
    exact ⟨y,yz.trans zh,late,last⟩

/-- A member next to one of our ends, on the inner side of a foreign centre 200 or more pitches further in, cannot
be there either. Dates after the strike need it 126 pitches or more inside the row. -/
theorem Urgent.near_no_foreign_inner (q : e.Urgent k v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) {c : Bool} {O : ℤ} {n m : ℕ} (diff : e.y ≠ O) (on : n < j.s.Q)
    (near : |Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)-Nineteen.place j.s O n| < (j.s.B:ℤ))
    (edge : if c then (n:ℤ)+200 ≤ center j.s else center j.s+200 ≤ (n:ℤ)) (small : m ≤ 224)
    (mem : belonging j.A O (O+((n:ℤ)-(m:ℤ)*sign c)*j.s.B) t)
    (lo : b ≤ t+99000000000*j.s.high) (hi : t ≤ v+60000000*j.s.high)
    (safe : t+3*j.s.high ≤ e.u ∨ t+20*j.s.high ≤ v ∨ ∀ z s, hitAt j.s j.L j.h e.y e.a false z s →
      127*(j.s.B:ℤ) ≤ (z-Nineteen.place j.s e.y (if c then 0 else j.s.Q-1))*sign c) : False := by
  have size := q.core.size
  have scale : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have wide : (4000:ℤ)*j.s.B ≤ (j.s.next.B:ℤ) := by
    rw [(limits j.s).1]
    exact_mod_cast Nat.mul_le_mul_right j.s.B (show 4000 ≤ j.s.Q by omega)
  obtain ⟨w,u,eq,warm,past,wait,prior⟩ := q.near_absent f init big diff near
  have oni : (if c then 0 else j.s.Q-1) < j.s.Q := by split <;> omega
  have stop : b ≤ e.v := q.land.drySide.le.trans (le_self_add.trans q.room.le)
  have zb : w+299999999997*j.s.high+3*j.s.high = b := by rw [eq]; ring
  have lt : w+299999999997*j.s.high ≤ b := le_self_add.trans zb.le
  have cap : t ≤ w+reachSpan j.s := by
    refine hi.trans ((add_le_add_left q.land.room _).trans ?_)
    rw [eq]
    unfold Locus.reachSpan
    rw [show w+300000000000*j.s.high+20*j.s.high+60000000*j.s.high = w+300060000020*j.s.high by ring]
    refine add_le_add_right (mul_le_mul_of_nonneg_right ?_ zero_le) _
    exact_mod_cast (show 300060000020 ≤ 10000000*j.s.Q by omega)
  obtain ⟨z,zt,late,last⟩ := near_walk f (dir:=c) (T:=t) on eq warm past wait prior cap
    (by
      intro y dist
      refine near_quiet f size q.first q.hit eq.symm q.land.starts oni ?_ (lt.trans stop) ?_
      · have := abs_sub_le y (Nineteen.place j.s O n) (Nineteen.place j.s e.y (if c then 0 else j.s.Q-1))
        rw [abs_sub_comm (Nineteen.place j.s O n)] at this
        omega
      rcases q.land.choice with same|gone
      · exact .inl (zb.le.trans same.le)
      exact .inr (.inl ((add_le_add_left lt _).trans gone.le)))
    (by
      intro l hl
      have bound : (l:ℤ)*j.s.B ≤ 224*j.s.B := mul_le_mul_of_nonneg_right (by omega) scale.le
      have zero : 0 ≤ (l:ℤ)*j.s.B := mul_nonneg (by simp) scale.le
      have line : O+((n:ℤ)-(l:ℤ)*sign c)*j.s.B = Nineteen.place j.s O n-(l:ℤ)*j.s.B*sign c := by
        unfold Nineteen.place; ring
      rw [line]
      refine near_quiet f size q.first q.hit eq.symm q.land.starts oni ?_ (hi.trans q.room.le) ?_
      · rw [abs_lt] at near
        have : |Nineteen.place j.s O n-(l:ℤ)*j.s.B*sign c-Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)| ≤
            225*j.s.B := by
          rw [abs_le]
          cases c <;> simp only [sign,Bool.false_eq_true,ite_true,ite_false] at near ⊢ <;> omega
        omega
      refine safe.imp_right (Or.imp_right fun far z s h => ?_)
      have away := far z s h
      rw [abs_lt] at near
      rw [lt_abs]
      cases c <;> simp only [sign,Bool.false_eq_true,ite_true,ite_false] at near away ⊢ <;> omega)
    edge size m small t le_rfl mem (by
      refine le_trans ?_ (add_le_add_right (show 99000000000*j.s.high+(m:Time)*(3205700*j.s.high) ≤
        100000000000*j.s.high from ?_) t)
      · rw [←add_assoc]
        exact add_le_add_left lo _
      rw [←mul_assoc,←add_mul]
      refine mul_le_mul_of_nonneg_right ?_ zero_le
      exact_mod_cast (show 99000000000+m*3205700 ≤ 100000000000 by omega))
  refine q.near_exclude f init big (c:=c) (c':=c) (O:=O) (n:=n) (M:=0) (r:=0) (t:=z) diff on near
    (by decide) (by decide) ?_ ?_ late (zt.trans hi) ?_
  · intro l hl
    obtain rfl : l = 0 := by omega
    refine ⟨n,?_,⟨by simp,by exact_mod_cast on⟩,edge⟩
    simp [Locus.ray,Nineteen.place]
  · simpa [Locus.ray] using last
  rcases safe with early|early|far
  · exact .inl ((add_le_add_left zt _).trans early)
  · exact .inr (.inl ((add_le_add_left zt _).trans early))
  refine .inr (.inr fun l hl y s h => ?_)
  have away := far y s h
  have bound : (l:ℤ)*j.s.B ≤ 120*j.s.B := mul_le_mul_of_nonneg_right (by omega) scale.le
  have line : (Locus.ray j.s (Nineteen.place j.s O n) c).place (32*0+l) =
      Nineteen.place j.s O n+(l:ℤ)*j.s.B*sign c := by
    simp only [Locus.ray,mul_zero,zero_add]; ring
  rw [line]
  rw [abs_lt] at near
  rw [lt_abs]
  cases c <;> simp only [sign,Bool.false_eq_true,ite_true,ite_false] at near away ⊢ <;> omega

/-- The one range not covered: the conflicting pitch is less than 200 pitches short of the foreign centre or past
it, while the member itself is less than 200 pitches past that centre or short of it. -/
def nearMiddle (s : Level) (c : Bool) (n m : ℕ) : Prop :=
  if c then center s < (n:ℤ)+200 ∧ (n:ℤ) < m+center s+200
  else (n:ℤ) < center s+200 ∧ center s < (n:ℤ)+m+200

/-- Both sides together. A member m ≤ 224 pitches outside one of our ends, of a colony that covers that end pitch
(its pitch n is in conflict with it), cannot be there unless that end is near its centre. -/
theorem Urgent.near_no_foreign (q : e.Urgent k v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) {c : Bool} {O : ℤ} {n m : ℕ} (diff : e.y ≠ O) (on : n < j.s.Q)
    (near : |Nineteen.place j.s e.y (if c then 0 else j.s.Q-1)-Nineteen.place j.s O n| < (j.s.B:ℤ))
    (small : m ≤ 224) (mid : ¬nearMiddle j.s c n m)
    (mem : belonging j.A O (O+((n:ℤ)-(m:ℤ)*sign c)*j.s.B) t)
    (lo : b ≤ t+99000000000*j.s.high) (hi : t ≤ v+60000000*j.s.high)
    (safe : t+3*j.s.high ≤ e.u ∨ t+20*j.s.high ≤ v ∨ ∀ z s, hitAt j.s j.L j.h e.y e.a false z s →
      127*(j.s.B:ℤ) ≤ (z-Nineteen.place j.s e.y (if c then 0 else j.s.Q-1))*sign c) : False := by
  by_cases edge : if c then (n:ℤ)+200 ≤ center j.s else center j.s+200 ≤ (n:ℤ)
  · exact q.near_no_foreign_inner f init big diff on near edge small mem lo hi safe
  have size := q.core.size
  have scale : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have center₀ : center j.s = (j.s.Q:ℤ)/2 := rfl
  have far : if c then center j.s+200 ≤ (n:ℤ)-m else (n:ℤ)+m+200 ≤ center j.s := by
    unfold nearMiddle at mid
    cases c <;> simp only [Bool.false_eq_true,ite_true,ite_false] at edge mid ⊢ <;> omega
  have ray (l : ℕ) : (Locus.ray j.s (Nineteen.place j.s O n) (!c)).place l = O+((n:ℤ)-(l:ℤ)*sign c)*j.s.B := by
    cases c <;> simp only [Locus.ray,Nineteen.place,sign,Bool.not_true,Bool.not_false,Bool.false_eq_true,
      ite_true,ite_false] <;> ring
  obtain ⟨M,r,M6,r32,cut,back⟩ : ∃ M r : ℕ, M ≤ 6 ∧ r ≤ 32 ∧ 32*M+r = m ∧ 32*M ≤ m := by
    by_cases h : m = 224
    · exact ⟨6,32,le_rfl,le_rfl,by omega,by omega⟩
    exact ⟨m/32,m%32,by omega,by omega,by omega,by omega⟩
  refine q.near_exclude f init big (c:=c) (c':=!c) (O:=O) (n:=n) (M:=M) (r:=r) (t:=t) diff on near M6 r32
    ?_ (by rw [cut,ray]; exact mem) (lo.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)) hi ?_
  · intro l hl
    refine ⟨(n:ℤ)-((32*l:ℕ):ℤ)*sign c,ray _,?_,?_⟩
    · unfold innerAddr
      cases c <;> simp only [sign,Bool.false_eq_true,ite_true,ite_false] at far ⊢ <;> omega
    cases c <;> simp only [sign,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at far ⊢ <;>
      omega
  refine safe.imp_right (Or.imp_right fun away l hl z s h => ?_)
  have gap := away z s h
  have zero : 0 ≤ ((32*M+l:ℕ):ℤ)*j.s.B := mul_nonneg (Int.natCast_nonneg _) scale.le
  have line : (Locus.ray j.s (Nineteen.place j.s O n) (!c)).place (32*M+l) =
      Nineteen.place j.s O n-((32*M+l:ℕ):ℤ)*j.s.B*sign c := by
    rw [ray]; unfold Nineteen.place; ring
  rw [line]
  rw [abs_lt] at near
  rw [lt_abs]
  cases c <;> simp only [sign,Bool.false_eq_true,ite_true,ite_false] at near gap ⊢ <;> omega
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.near_no_foreign_inner
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.near_no_foreign
