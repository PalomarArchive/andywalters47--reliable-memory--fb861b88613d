module

public import Cont.Turned20
public import Cont.Armpair

/-! **Neighbouring cells of a full arm are linked.** All Q cells of an arm toward D stand over the row of z, past `stopAt`, on
[0,N]. Then from date 269 H on each cell has the age of its outer neighbour or one more, and all cells have one colour.

`heeds`: the purge clock of a standing arm cell which needs a sibling on one side forces, within 266 upper dwells, a write all
of whose reads show the sibling there. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n m i q : ℕ} {t u w : Time} {D dir : Bool}

/-- **A clock which runs at every write.** -/
theorem drained {R : ℕ → ℕ} {H L : ℕ} (H0 : 0 < H) (down : ∀ n, n < L → R (n+1) ≤ R n)
    (beat : ∀ n, n+H ≤ L → ∃ q, n ≤ q ∧ q < n+H ∧ R (q+1) < R q) (c : ℕ) (cL : c*H ≤ L) : R (c*H)+c ≤ R 0 := by
  have mono (m n : ℕ) (mn : m ≤ n) (nL : n ≤ L) : R n ≤ R m := by
    induction n, mn using Nat.le_induction with
    | base => exact le_rfl
    | succ n mn ih => exact (down n (by omega)).trans (ih (by omega))
  induction c with
  | zero => simp
  | succ c ih =>
    have e : (c+1)*H = c*H+H := by ring
    rw [e] at cL ⊢
    obtain ⟨q,l,h,s⟩ := beat (c*H) cL
    have a1 := ih (by omega)
    have a2 := mono (c*H) q l (by omega)
    have a3 := mono (q+1) (c*H+H) (by omega) cL
    omega

/-- A read of a write at date n+1 saw the cell of date n. -/
theorem Watched.same_read (_ : Watched j z a N) (r : PhysicalRead j.A (pt j z k) u (date a (n+1))) :
    j.A.h (pt j z k) u = j.A.h (pt j z k) (date a n) := by
  rcases le_total u (date a n) with q|q
  · exact (r.held _ q (date_lt.mpr (Nat.lt_succ_self n))).symm
  · obtain ⟨i,l,_,b,s⟩ := grid_of (j := j) q r.before.le
    have : i = n := by
      have := date_lt.mp (b.trans_lt r.before)
      omega
    rw [s,this]

/-- **A standing live cell writes at least once per upper dwell.** -/
theorem Watched.moves (W : Watched j z a N) (k0 : 0 ≤ k) (kQ : k < j.s.Q) (_late : highN j.s ≤ n) (nN : n ≤ N)
    (live : ∀ q, n ≤ q+highN j.s → q ≤ n → liveAt j z k (date a q))
    (held : ∀ q, n ≤ q+highN j.s → q ≤ n → j.A.h (pt j z k) (date a q) = j.A.h (pt j z k) (date a (n-highN j.s))) :
    False := by
  have run := W.runs (m := n-highN j.s) k0 kQ nN fun i l e => live i (by omega) e
  have e : date a (n-highN j.s)+j.A.M.P.upper = date a n := by
    change date a (n-highN j.s)+((highN j.s:ℕ):Time) = _
    rw [← date_add]
    congr 1
    omega
  have sat : Fourteen.up j.A.M j.A.h (pt j z k) (date a n) := fun u l r => run.occupied u
    (le_of_add_le_add_right (e.le.trans r)) l
  have obs : Fourteen.observed j.A.M j.A.h (pt j z k) (date a n) := fun v l r => run.checks v
    (le_of_add_le_add_right (e.le.trans r.le)) l
  obtain ⟨v,vn,nv,sw⟩ := last_switch run.passed sat obs (le_add_self.trans e.le)
  obtain ⟨b,rfl⟩ := switches_integer j.gridline sw
  have lo : date a (n-highN j.s) < ((b:ℕ):Time) := by
    rw [← e] at nv
    exact lt_of_add_lt_add_right nv
  have lo' : a+(n-highN j.s) < b := by unfold date at lo; exact_mod_cast lo
  have hi' : b ≤ a+n := by unfold date at vn; exact_mod_cast vn
  obtain ⟨q,rfl⟩ : ∃ q, b = a+(q+1) := ⟨b-a-1,by omega⟩
  have pos : (0:Time) < ((a+(q+1):ℕ):Time) := by exact_mod_cast (by omega : 0 < a+(q+1))
  have h1 := held (q+1) (by omega) (by omega)
  have h2 := held q (by omega) (by omega)
  have left : leftValue j.A.h (pt j z k) ((a+(q+1):ℕ):Time) (j.A.h (pt j z k) (date a q)) := by
    refine ⟨date a q,date_lt.mpr (Nat.lt_succ_self q),fun t l r => ?_⟩
    obtain ⟨i,x,y,b,s⟩ := grid_of (j := j) l.le (r.le : t ≤ date a (q+1))
    have : i = q := by
      have := date_lt.mp (b.trans_lt (r : t < date a (q+1)))
      omega
    rw [s,this]
  rcases sw with o|⟨s,ls,ne⟩
  · exact pos.ne' o
  · exact ne ((h1.trans h2.symm).trans (left_unique left ls))

/-- The needs of a cell which stands without protection on the side dir. -/
def needs (j : Stage p d) (x : ℤ) (dir : Bool) (t : Time) : Prop :=
  (atCell j.A ⟨x,t⟩).kind.live ∧ (atCell j.A ⟨x,t⟩).kind ≠ .member ∧ ¬protectedNow (atCell j.A ⟨x,t⟩) dir

theorem needs_congr {x : ℤ} (e : j.A.h x t = j.A.h x u) : needs j x dir t ↔ needs j x dir u := by
  unfold needs atCell
  rw [e]

/-- **Within 266 upper dwells a write comes all of whose reads show the needed sibling.** -/
theorem Watched.heeds (W : Watched j z a N) (k0 : 0 ≤ k) (kQ : k < j.s.Q) (late : highN j.s ≤ m)
    (mN : m+266*highN j.s ≤ N) (all : ∀ n, m ≤ n → n ≤ m+266*highN j.s → needs j (pt j z k) dir (date a n)) :
    ∃ n, m ≤ n ∧ n < m+266*highN j.s ∧
      j.A.h (pt j z k) (date a (n+1)) ≠ j.A.h (pt j z k) (date a n) ∧
      ∀ u, PhysicalRead j.A (pt j z k) u (date a (n+1)) → j.contact (pt j z k) dir u := by
  by_contra! no
  let c := actualPurge j
  have live (n : ℕ) (l : m ≤ n) (h : n ≤ m+266*highN j.s) : liveAt j z k (date a n) := (all n l h).1
  have step (n : ℕ) (l : m ≤ n) (h : n < m+266*highN j.s)
      (ch : j.A.h (pt j z k) (date a (n+1)) ≠ j.A.h (pt j z k) (date a n)) :
      Fourteen.remaining j.A.F c.phase (j.A.h (pt j z k) (date a (n+1))) <
        Fourteen.remaining j.A.F c.phase (j.A.h (pt j z k) (date a n)) := by
    obtain ⟨u,r,off⟩ := no n l h ch
    have same := W.same_read r
    have nd : needs j (pt j z k) dir u := (needs_congr same).mpr (all n l h.le)
    have pg : purgeAt (neighborsAt j.A (pt j z k) u) (j.A.F (j.A.h (pt j z k) u)).depth :=
      ⟨dir,⟨nd.1,fun s => off (Locus.contact s).1,nd.2.2⟩,.inr (.inl nd.2.1)⟩
    have lv := live (n+1) (by omega) (by omega)
    have e := c.call (atTime j.A.h u) (pt j z k) _ r.called pg lv
    have lu : (j.A.F (j.A.h (pt j z k) u)).kind.live := nd.1
    rw [← same,Fourteen.remaining,Fourteen.remaining,Fourteen.status,Fourteen.status,ite_eq_left lu,
      ite_eq_left (show (j.A.F (j.A.h (pt j z k) (date a (n+1)))).kind.live from lv)]
    change Fourteen.left (Fourteen.meter j.A.F c.phase (j.A.h (pt j z k) (date a (n+1)))) <
      Fourteen.left (Fourteen.meter j.A.F c.phase (j.A.h (pt j z k) u))
    have e' : Fourteen.left (Fourteen.meter j.A.F c.phase (j.A.h (pt j z k) u)) = _ := Fourteen.drops _ (by decide) e
    rw [e']
    exact Nat.lt_succ_self _
  have H0 := highN_pos j
  have D' := drained (R := fun n => Fourteen.remaining j.A.F c.phase (j.A.h (pt j z k) (date a (m+n))))
    (H := highN j.s) (L := 266*highN j.s) H0 (fun n h => by
      by_cases e : j.A.h (pt j z k) (date a (m+n+1)) = j.A.h (pt j z k) (date a (m+n))
      · exact (congrArg _ e).le
      · exact (step (m+n) (by omega) (by omega) e).le) (fun n h => by
      by_contra! still
      have held (q : ℕ) (l : n ≤ q) (e : q ≤ n+highN j.s) :
          j.A.h (pt j z k) (date a (m+q)) = j.A.h (pt j z k) (date a (m+n)) := by
        induction q, l using Nat.le_induction with
        | base => rfl
        | succ q l ih =>
          rw [← ih (by omega)]
          by_contra ch
          exact (still q l (by omega)).not_gt (step (m+q) (by omega) (by omega) ch)
      exact W.moves k0 kQ (by omega : highN j.s ≤ m+n+highN j.s) (by omega) (fun q l e => live q (by omega) (by omega))
        fun q l e => by
          have := held (q-m) (by omega) (by omega)
          rwa [show m+(q-m) = q by omega,show m+n = m+n+highN j.s-highN j.s by omega] at this) 266 le_rfl
  have top : Fourteen.remaining j.A.F c.phase (j.A.h (pt j z k) (date a (m+0))) ≤ 265 := by
    rw [Fourteen.remaining,Fourteen.status,
      ite_eq_left (show (j.A.F (j.A.h (pt j z k) (date a (m+0)))).kind.live from live (m+0) (by omega) (by omega))]
    exact (Fourteen.range _ (by decide : 0 < p₁)).2
  have : Fourteen.remaining j.A.F c.phase (j.A.h (pt j z k) (date a (m+266*highN j.s)))+266 ≤
      Fourteen.remaining j.A.F c.phase (j.A.h (pt j z k) (date a (m+0))) := D'
  omega

namespace Row
variable (R : Row j z a N D) (V : Sight j z a N D)
include R V

/-- **March of an arm cell, for every one of its reads.** -/
theorem march_read (r : PhysicalRead j.A (pt j z (spot j D i)) u (date a (n+1)))
    (same : j.A.h (pt j z (spot j D i)) u = j.A.h (pt j z (spot j D i)) (date a n)) (qn : q ≤ n)
    (st : ∀ y, j.A.h y u = j.A.h y (date a q)) (nN : n+1 ≤ N) (x : tArm j z a N D i n) (y : tArm j z a N D i (n+1))
    (ne : tAge j z a D i (n+1) ≠ tAge j z a D i n) :
    tAge j z a D i (n+1) = tAge j z a D i n+1 ∧ tArm j z a N D i q ∧
      tAge j z a D i q = tAge j z a D i n ∧
      (i+1 < j.s.Q → tArm j z a N D (i+1) q → tAge j z a D (i+1) q ≤ tAge j z a D i q →
        tAge j z a D i q ≤ tAge j z a D (i+1) q+1 → tAge j z a D i q ≤ tAge j z a D (i+1) q) ∧
      (∀ k, k+1 = i → tArm j z a N D k q → tAge j z a D i q ≤ tAge j z a D k q →
        tAge j z a D k q ≤ tAge j z a D i q+1 → tAge j z a D i q+1 ≤ tAge j z a D k q) := by
  obtain ⟨k0,kQ⟩ := spot_in (j := j) (D := D) x.1
  have xu : armAt j z D (spot j D i) u := (armAt_congr same).mpr x.2.2
  have xq : tArm j z a N D i q := ⟨x.1,by omega,(armAt_congr (st _)).mp xu⟩
  have aq : tAge j z a D i q = tAge j z a D i n := by
    unfold tAge cellAt atCell
    rw [← st,same]
  have f : Follows (j.readControl (pt j z (spot j D i)) u) (j.cell (j.A.h (pt j z (spot j D i)) (date a (n+1)))).2 :=
    j.physical (atTime j.A.h u) _ _ r.called
  have g : (j.readControl (pt j z (spot j D i)) u).center.2.kind = .growth D := xu.1
  have out : (j.cell (j.A.h (pt j z (spot j D i)) (date a (n+1)))).2.kind ≠ .member := fun e =>
    Kind.noConfusion ((show (atCell j.A ⟨pt j z (spot j D i),date a (n+1)⟩).kind = .member from e).symm.trans y.2.2.1)
  obtain ⟨_,_,_,age⟩ := arm_motion f (growth_live g) y.2.2.live out
  have hc : (cells (j.readControl (pt j z (spot j D i)) u)).center = cellAt j z a D i q := cell_same st
  have new : tAge j z a D i (n+1) = (movement (j.readControl (pt j z (spot j D i)) u)).1.age.val := by rw [age]; rfl
  unfold movement at new
  rcases march_cases (cells (j.readControl (pt j z (spot j D i)) u))
    (j.readControl (pt j z (spot j D i)) u).center.2.marchWait with ⟨_,M,e⟩|⟨_,e1,_⟩
  swap
  · rw [e1,hc] at new
    exact (ne (new.trans aq)).elim
  have up := (plus_age M.2.1).1
  rw [e,up,hc] at new
  have low := M.2.1
  rw [hc] at low
  refine ⟨by rw [new]; exact congrArg (·+1) aq,xq,aq,fun iq yq lo hi => ?_,fun k e yq lo hi => ?_⟩
  · obtain ⟨l0,lQ⟩ := spot_in (j := j) (D := D) iq
    rw [spot_next] at l0 lQ
    have link := R.arms iq xq yq lo hi
    have pc : j.contact (pt j z (spot j D i)) D u := by
      change siblings (atCell j.A ⟨pt j z (spot j D i),u⟩) (atCell j.A ⟨Gap15.near j.A (pt j z (spot j D i)) D,u⟩) D
      rw [near_mate,spot_mate,cell_same st,cell_same st]
      exact link
    obtain ⟨adj,side⟩ := sees pc (fun h => (V.clear i q iq (by omega)).1 ((shadow_same st).mp h))
    have side' : (cells (j.readControl (pt j z (spot j D i)) u)).side D = cellAt j z a D (i+1) q := by
      rw [side,near_mate,spot_mate]
      exact cell_same st
    rcases M.2.2 D adj (by rw [side',hc]; exact link) with h|h
    · rw [side',hc] at h
      exact plus_outer (arm_ahead xq.2.2.2.1 (yq.2.2.2.1.trans (by rw [spot_next])) k0 kQ l0 lQ) low h
    · exact Kind.noConfusion (h.1.symm.trans g)
  · subst e
    obtain ⟨l0,lQ⟩ := spot_in (j := j) (D := D) yq.1
    have k0' := k0
    have kQ' := kQ
    rw [spot_next] at k0' kQ'
    have link := Thirteen.swap _ _ D (R.arms x.1 yq xq lo hi)
    have pc : j.contact (pt j z (spot j D (k+1))) (!D) u := by
      change siblings (atCell j.A ⟨pt j z (spot j D (k+1)),u⟩)
        (atCell j.A ⟨Gap15.near j.A (pt j z (spot j D (k+1))) (!D),u⟩) (!D)
      rw [near_mate,spot_back,cell_same st,cell_same st]
      exact link
    obtain ⟨adj,side⟩ := sees pc (fun h => (V.clear k q x.1 (by omega)).2 ((shadow_same st).mp h))
    have side' : (cells (j.readControl (pt j z (spot j D (k+1))) u)).side (!D) = cellAt j z a D k q := by
      rw [side,near_mate,spot_back]
      exact cell_same st
    rcases M.2.2 (!D) adj (by rw [side',hc]; exact link) with h|h
    · rw [side',hc] at h
      have U := (Twelve.stages j.s).2
      have pi : (cellAt j z a D (k+1) q).age.val+1 ≤ (cellAt j z a D k q).age.val ∨
          ((cellAt j z a D k q).age.val = 0 ∧ (cellAt j z a D (k+1) q).age.val+2 = j.s.U) :=
        plus_inner (arm_ahead yq.2.2.2.1 (xq.2.2.2.1.trans (by rw [spot_next])) l0 lQ k0' kQ') low h
      have lo' : (cellAt j z a D (k+1) q).age.val ≤ (cellAt j z a D k q).age.val := lo
      change (cellAt j z a D (k+1) q).age.val+1 ≤ (cellAt j z a D k q).age.val
      omega
    · exact Kind.noConfusion (h.1.symm.trans g)

end Row

/-- A full arm toward D stands over the row of z on [0,N]. -/
def fullArm (j : Stage p d) (z : ℤ) (a N : ℕ) (D : Bool) : Prop :=
  ∀ i, i < j.s.Q → ∀ n, n ≤ N → armAt j z D (spot j D i) (date a n)

theorem fullArm.at' (F : fullArm j z a N D) (iQ : i < j.s.Q) (nN : n ≤ N) : tArm j z a N D i n := ⟨iQ,nN,F i iQ n nN⟩

theorem away_out (iQ : i+1 < j.s.Q) : SteadyBirth.inner j (spot j D i) D := by
  cases D <;> simp only [spot,SteadyBirth.inner,Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem away_in (i : ℕ) : SteadyBirth.inner j (spot j D (i+1)) (!D) := by
  cases D <;> simp only [spot,SteadyBirth.inner,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true] <;>
    push_cast <;> omega

theorem fullArm.needs (F : fullArm j z a N D) (fund : funded j.s) (iQ : i < j.s.Q) (nN : n ≤ N)
    (inn : SteadyBirth.inner j (spot j D i) dir) : needs j (pt j z (spot j D i)) dir (date a n) := by
  have x := F.at' iQ nN
  have g : (atCell j.A ⟨pt j z (spot j D i),date a n⟩).kind = .growth D := x.2.2.1
  have old : stopAt j.s < (atCell j.A ⟨pt j z (spot j D i),date a n⟩).age.val := x.2.2.2.2
  have cs := fund.retrieved
  have ends := (row_end (dir := dir) (.inl x)).not.mpr (not_not_intro inn)
  refine ⟨x.2.2.live,fun h => Kind.noConfusion (g.symm.trans h),?_⟩
  rintro (⟨h,_⟩|⟨_,h|h⟩|⟨_,_,h⟩|⟨h,_⟩)
  · exact Kind.noConfusion (g.symm.trans h)
  · exact (cs.trans_lt old).not_ge h.2
  · exact old.not_ge h.2
  · exact ends h
  · exact Kind.noConfusion (g.symm.trans h)

/-- The date of a read, with both bounds. -/
theorem read_floor {x : ℤ} (r : PhysicalRead j.A x u (date a (n+1))) (late : highN j.s ≤ n) :
    ∃ q, q ≤ n ∧ n < q+highN j.s ∧ u < date a (q+1) ∧ ∀ y, j.A.h y u = j.A.h y (date a q) := by
  have sh : date a (n+1) < u+((highN j.s:ℕ):Time) := r.short
  have e1 : date a (n+1) = date a (n+1-highN j.s)+((highN j.s:ℕ):Time) := by
    rw [← date_add]
    congr 1
    omega
  rw [e1] at sh
  have lo : a+(n+1-highN j.s) ≤ ⌊u⌋₊ := Nat.le_floor (lt_of_add_lt_add_right sh).le
  have hi : ⌊u⌋₊ < a+(n+1) := (Nat.floor_lt zero_le).mpr r.before
  have up : u < date a (⌊u⌋₊-a+1) := by
    unfold date
    rw [show a+(⌊u⌋₊-a+1) = ⌊u⌋₊+1 by omega]
    exact_mod_cast Nat.lt_floor_add_one u
  refine ⟨⌊u⌋₊-a,by omega,by omega,up,fun y => ?_⟩
  obtain ⟨i,_,_,b,s⟩ := grid_of (j := j) (m := ⌊u⌋₊-a) (n := n+1) (a := a) (t := u) (by
    unfold date
    rw [show a+(⌊u⌋₊-a) = ⌊u⌋₊ by omega]
    exact Nat.floor_le zero_le) r.before.le
  have : i = ⌊u⌋₊-a := by
    have := date_lt.mp (b.trans_lt up)
    omega
  rw [s,this]

namespace Clean
variable (C : Clean j z a N) (F : fullArm j z a N D)
include C F

/-- The colour of a cell of a full arm does not change. -/
theorem arm_tint (iQ : i < j.s.Q) (nN : n ≤ N) : tone (cellAt j z a D i n) = tone (cellAt j z a D i 0) := by
  obtain ⟨k0,kQ⟩ := spot_in (j := j) (D := D) iQ
  induction n with
  | zero => rfl
  | succ n ih => exact (C.watched.tone_step k0 kQ nN (F i iQ n (by omega)).live (F i iQ (n+1) nN)).trans (ih (by omega))

/-- **A full arm has one colour.** -/
theorem arm_hue (room : 267*highN j.s ≤ N) (iQ : i+1 < j.s.Q) (nN : n ≤ N) :
    tone (cellAt j z a D i n) = tone (cellAt j z a D (i+1) n) := by
  obtain ⟨k0,kQ⟩ := spot_in (j := j) (D := D) (show i < j.s.Q by omega)
  obtain ⟨m,l,h,ch,all⟩ := C.watched.heeds (dir := D) k0 kQ (le_refl (highN j.s)) (by omega)
    fun n _ e => F.needs C.fund (by omega) (by omega) (away_out iQ)
  obtain ⟨u,r,_⟩ := C.watched.follows k0 kQ (by omega) ch (F i (by omega) (m+1) (by omega)).live
  obtain ⟨q,qm,_,_,st⟩ := read_floor r l
  have sib : siblings (atCell j.A ⟨pt j z (spot j D i),u⟩) (atCell j.A ⟨Gap15.near j.A (pt j z (spot j D i)) D,u⟩) D := all u r
  rw [near_mate,spot_mate] at sib
  have e : tone (cellAt j z a D i q) = tone (cellAt j z a D (i+1) q) := by
    have xq := F.at' (i := i) (n := q) (by omega) (by omega)
    have yq := F.at' (n := q) iQ (by omega)
    rw [cell_same st,cell_same st] at sib
    change siblings (cellAt j z a D i q) (cellAt j z a D (i+1) q) D at sib
    refine Prod.ext sib.2.2.2.1 ?_
    rcases sib.2.2.1 with w|w
    · exact (w.2.2.2.1.2 (xq.2.2.1 ▸ along_growth D) (yq.2.2.1 ▸ along_growth D)).2
    · have old : stopAt j.s < (cellAt j z a D i q).age.val := xq.2.2.2.2
      have old' : stopAt j.s < (cellAt j z a D (i+1) q).age.val := yq.2.2.2.2
      rcases w.crossing with ⟨_,c⟩|⟨_,c⟩ <;> unfold cutPair at c <;> omega
  rw [C.arm_tint F (by omega) nN,C.arm_tint F iQ nN,← C.arm_tint F (n := q) (by omega) (by omega),e,C.arm_tint F iQ (by omega)]

theorem arm_row (room : 267*highN j.s ≤ N) : Row j z a N D :=
  ⟨C.watched,fun _ _ iQ nN _ _ => .of_tone (C.arm_hue F room iQ nN),
    fun i n iQ nN _ _ _ _ c _ _ => ((F i (by omega) (n+1) nN).not_claim c).elim⟩

theorem arm_sight : Sight j z a N D := C.sight fun i n x => ((F i x.1 n x.2.1).not_claim x.2.2).elim

theorem arm_up (iQ : i < j.s.Q) (mn : m ≤ n) (nN : n ≤ N) : tAge j z a D i m ≤ tAge j z a D i n := by
  obtain ⟨k0,kQ⟩ := spot_in (j := j) (D := D) iQ
  exact C.watched.arm_ages mn nN k0 kQ fun q _ e => F i iQ q (e.trans nN)

theorem arm_slow (iQ : i < j.s.Q) (mN : m+highN j.s ≤ N) : tAge j z a D i (m+highN j.s) ≤ tAge j z a D i m+1 := by
  obtain ⟨k0,kQ⟩ := spot_in (j := j) (D := D) iQ
  have sp := (C.rowsites _ k0 kQ).speed (Nat.le_add_right m (highN j.s)) mN fun q _ e => (F i iQ q (e.trans mN)).arm
  have top := tread_low (j.data (pt j z (spot j D i)) (date a (m+highN j.s)))
  have bot := tread_high (j.data (pt j z (spot j D i)) (date a m))
  have r := ratio j.s
  have pos := low_pos j.s
  change (j.data (pt j z (spot j D i)) (date a (m+highN j.s))).repair.age.val ≤
    (j.data (pt j z (spot j D i)) (date a m)).repair.age.val+1
  by_contra! far
  have gap : tread (j.data (pt j z (spot j D i)) (date a m))+132 ≤
      tread (j.data (pt j z (spot j D i)) (date a (m+highN j.s))) := by omega
  have := Nat.mul_le_mul_left (lowN j.s) gap
  simp only [mul_add] at this sp
  omega

/-- The writes of position i. -/
def _root_.Gacs.Paper.SteadyBirth.wrote (j : Stage p d) (z : ℤ) (a : ℕ) (D : Bool) (i n : ℕ) : Prop :=
  j.A.h (pt j z (spot j D i)) (date a (n+1)) ≠ j.A.h (pt j z (spot j D i)) (date a n)

/-- The dates of the reads of the write at n+1. -/
def _root_.Gacs.Paper.SteadyBirth.readOn (j : Stage p d) (z : ℤ) (a : ℕ) (D : Bool) (i n q : ℕ) : Prop :=
  q ≤ n ∧ n < q+highN j.s ∧ ∃ u, PhysicalRead j.A (pt j z (spot j D i)) u (date a (n+1)) ∧ u < date a (q+1) ∧
    ∀ y, j.A.h y u = j.A.h y (date a q)

theorem arm_reads (iQ : i < j.s.Q) (late : highN j.s ≤ n) (nN : n+1 ≤ N) (w : wrote j z a D i n) :
    ∃ q, readOn j z a D i n q := by
  obtain ⟨k0,kQ⟩ := spot_in (j := j) (D := D) iQ
  obtain ⟨u,r,_⟩ := C.watched.follows k0 kQ nN w (F i iQ (n+1) nN).live
  obtain ⟨q,a1,a2,a3,a4⟩ := read_floor r late
  exact ⟨q,a1,a2,u,r,a3,a4⟩

omit C F in
theorem _root_.Gacs.Paper.SteadyBirth.reads_after (mn : m < n) (w : wrote j z a D i m) (r : readOn j z a D i n q) : m+1 ≤ q := by
  obtain ⟨_,_,u,r,up,_⟩ := r
  by_contra! no
  exact r.stable _ (up.trans_le (date_le.mpr (by omega))) (date_lt.mpr (by omega)) (next_date w)

theorem arm_fire (room : 267*highN j.s ≤ N) (iQ : i < j.s.Q) (late : highN j.s ≤ n) (nN : n+1 ≤ N)
    (ne : tAge j z a D i (n+1) ≠ tAge j z a D i n) :
    wrote j z a D i n ∧ tAge j z a D i (n+1) = tAge j z a D i n+1 ∧ ∃ q, readOn j z a D i n q ∧
      tAge j z a D i q = tAge j z a D i n ∧
      (i+1 < j.s.Q → tArm j z a N D (i+1) q → tAge j z a D (i+1) q ≤ tAge j z a D i q →
        tAge j z a D i q ≤ tAge j z a D (i+1) q+1 → tAge j z a D i q ≤ tAge j z a D (i+1) q) ∧
      (∀ k, k+1 = i → tArm j z a N D k q → tAge j z a D i q ≤ tAge j z a D k q →
        tAge j z a D k q ≤ tAge j z a D i q+1 → tAge j z a D i q+1 ≤ tAge j z a D k q) := by
  have w : wrote j z a D i n := fun e => ne (by
    unfold tAge cellAt atCell
    rw [e])
  obtain ⟨q,a1,a2,u,r,a3,a4⟩ := C.arm_reads F iQ late nN w
  obtain ⟨up,_,aq,c1,c2⟩ := (C.arm_row F room).march_read (C.arm_sight F) r (C.watched.same_read r) a1 a4 nN (F.at' iQ (by omega))
    (F.at' iQ nN) ne
  exact ⟨w,up,q,⟨a1,a2,u,r,a3,a4⟩,aq,c1,c2⟩

omit C in
/-- Of two linked arm cells the inner one has the age of the outer one or one more. -/
theorem arm_kin (iQ : i+1 < j.s.Q) (qN : q ≤ N) (dirs : dir = D ∧ k = spot j D i ∨ dir = !D ∧ k = spot j D (i+1))
    (st : ∀ y, j.A.h y u = j.A.h y (date a q)) (con : j.contact (pt j z k) dir u) :
    tAge j z a D (i+1) q ≤ tAge j z a D i q ∧ tAge j z a D i q ≤ tAge j z a D (i+1) q+1 := by
  have x := F.at' (i := i) (by omega) qN
  have y := F.at' iQ qN
  have sib : tSib j z a D i q := by
    rcases dirs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · change siblings (atCell j.A ⟨_,u⟩) (atCell j.A ⟨Gap15.near j.A _ _,u⟩) _ at con
      rw [near_mate,spot_mate,cell_same st,cell_same st] at con
      exact con
    · change siblings (atCell j.A ⟨_,u⟩) (atCell j.A ⟨Gap15.near j.A _ _,u⟩) _ at con
      rw [near_mate,spot_back,cell_same st,cell_same st] at con
      have := Thirteen.swap _ _ (!D) con
      rwa [Bool.not_not] at this
  obtain ⟨k0,kQ⟩ := spot_in (j := j) (D := D) x.1
  obtain ⟨l0,lQ⟩ := spot_in (j := j) (D := D) iQ
  rw [spot_next] at l0 lQ
  have ah := arm_ahead x.2.2.2.1 (y.2.2.2.1.trans (by rw [spot_next])) k0 kQ l0 lQ
  have ah' : centerDist (cellAt j z a D i q) < centerDist (cellAt j z a D (i+1) q) := ah
  have gx : (cellAt j z a D i q).kind = .growth D := x.2.2.1
  have old : stopAt j.s < (cellAt j z a D i q).age.val := x.2.2.2.2
  have old' : stopAt j.s < (cellAt j z a D (i+1) q).age.val := y.2.2.2.2
  rcases sib.2.2.1 with w|w
  · rcases w.1 with ⟨_,l⟩|⟨b,_⟩
    · exact l
    · exact (lt_asymm ah' b).elim
  · exfalso
    rcases w.crossing with ⟨_,c0,_⟩|⟨_,c0,_⟩ <;> omega

/-- **The pair of the positions i and i+1 follows the two climbers.** -/
theorem arm_pair (room : 267*highN j.s ≤ N) (iQ : i+1 < j.s.Q) :
    Pairing (highN j.s) N (tAge j z a D i) (tAge j z a D (i+1)) (wrote j z a D i) (wrote j z a D (i+1))
      (readOn j z a D i) (readOn j z a D (i+1)) := by
  have iq : i < j.s.Q := by omega
  obtain ⟨k0,kQ⟩ := spot_in (j := j) (D := D) iq
  obtain ⟨l0,lQ⟩ := spot_in (j := j) (D := D) iQ
  refine ⟨fun m n l h => C.arm_up F iq l h,fun m n l h => C.arm_up F iQ l h,fun m h => C.arm_slow F iq h,
    fun m h => C.arm_slow F iQ h,fun n q _ r => ⟨r.1,r.2.1⟩,fun n q _ r => ⟨r.1,r.2.1⟩,fun n l h ne => ?_,fun n l h ne => ?_,
    fun m n q _ mn _ w r => reads_after mn w r,fun m n q _ mn _ w r => reads_after mn w r,fun m l h => ?_,fun m l h => ?_⟩
  · obtain ⟨w,up,q,r,aq,c,_⟩ := C.arm_fire F room iq l h ne
    exact ⟨w,up,q,r,aq,fun lo hi => c iQ (F.at' iQ (by have := r.1; omega)) lo hi⟩
  · obtain ⟨w,up,q,r,aq,_,c⟩ := C.arm_fire F room iQ l h ne
    exact ⟨w,up,q,r,aq,fun lo hi => c i rfl (F.at' iq (by have := r.1; omega)) lo hi⟩
  · obtain ⟨n,a1,a2,ch,all⟩ := C.watched.heeds (dir := D) k0 kQ l h
      fun n _ e => F.needs C.fund iq (by omega) (away_out iQ)
    refine ⟨n,a1,a2,ch,C.arm_reads F iq (by omega) (by omega) ch,fun q r => ?_⟩
    obtain ⟨b1,_,u,r,_,st⟩ := r
    exact arm_kin F iQ (by omega) (.inl ⟨rfl,rfl⟩) st (all u r)
  · obtain ⟨n,a1,a2,ch,all⟩ := C.watched.heeds (dir := !D) l0 lQ l h
      fun n _ e => F.needs C.fund iQ (by omega) (away_in i)
    refine ⟨n,a1,a2,ch,C.arm_reads F iQ (by omega) (by omega) ch,fun q r => ?_⟩
    obtain ⟨b1,_,u,r,_,st⟩ := r
    exact arm_kin F iQ (by omega) (.inr ⟨rfl,rfl⟩) st (all u r)

/-- **Neighbouring cells of a full arm are linked from date 269 H on.** -/
theorem arm_linked (iQ : i+1 < j.s.Q) (late : 269*highN j.s ≤ n) (nN : n ≤ N) :
    tAge j z a D (i+1) n ≤ tAge j z a D i n ∧ tAge j z a D i n ≤ tAge j z a D (i+1) n+1 :=
  (C.arm_pair F (by omega) iQ).touch late nN

end Clean

end
end Gacs.Paper.SteadyBirth
