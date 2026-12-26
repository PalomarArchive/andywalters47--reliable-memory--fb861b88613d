module

public import Cont.Turned7
public import Cont.Turned9

/-! **The row of a clean strip with layered members.** The clause `keep` of `Mine.Turned6` is not asked any more: the link of
two members is the layering of their ages (`Mine.Turned8`, `Mine.Turned9`).

* `Row.young4`: a converted member is at age 0 for four upper dwells and one date (as `Row.young`, one dwell more).
* `Watched.hue_step`: a cell which stays live keeps its color.
* `Clean.layered`: no cell is lost, the joints hold, neighbouring members are layered.
* `Clean.row`: the hypothesis `Row` from the candidate rule and ONE color at ONE date.
* `Clean.stays`: a claim of the row stays a claim. `Clean.whole_now`: at a date at which all positions are claims the row is
  whole, at once. `Clean.turned2`: a full linked arm in which a first cell converts becomes a row of claims.

Hypotheses which remain, all named: `Order` (the candidate rule), `Cold`, `Hush`, `Low`. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

section call
variable {s : Level} {i : Ten.Input (Control.S s)} {d : Control.D s}

/-- An arm cell never writes its logical colour. -/
theorem ink_kept (f : Follows i d) (l : i.center.2.kind.live) (lv : d.kind.live) (arm : Thirteen.along d.kind) :
    Thirteen.along i.center.2.kind ∧ d.core.val.dominant = i.center.2.core.val.dominant := by
  have nm : d.kind ≠ .member := fun h => member_off_arm (h ▸ arm)
  have ng : d.kind ≠ .germ := fun h => germ_off_arm (h ▸ arm)
  obtain ⟨_,h⟩ := f.survivor l lv
  obtain ⟨x,eq⟩ := f.on lv.1
  have dm : d.core.val.dominant = (change i).core.val.dominant := by rw [eq,put_core]; rfl
  have kd : d.kind = (change i).kind := f.kind
  rcases h with ⟨_,e⟩|⟨_,_,e⟩
  · rw [e] at dm kd
    have kc : d.kind = i.center.2.kind := kd
    have c1 : i.center.2.kind ≠ .member := fun h => nm (kc.trans h)
    have c2 : i.center.2.sprout.kind ≠ .germ := fun h => ng (kc.trans h)
    refine ⟨kc ▸ arm,dm.trans ?_⟩
    change dominantStep i = _
    unfold dominantStep
    dsimp only
    rw [ite_eq_left c2,ite_eq_right (fun h : Control.decision i => c1 h.2.2),ite_eq_right c1]
    rfl
  · rw [e] at kd
    exact (nm kd).elim

end call

variable {p : Design} {d : ℝ} {j : Stage p d} {z k l : ℤ} {a N M n m i c e : ℕ} {t u w : Time} {D : Bool}

namespace Row
variable (R : Row j z a N D) (V : Sight j z a N D)
include R V

/-- A member at age 0 stays there while it has changed at most four times since a full counter. -/
theorem fresh_run4 (sites : ∀ k : ℤ, 0 ≤ k → k < j.s.Q → Site j (pt j z k) a N) (cn : c ≤ n) (nN : n ≤ N)
    (near : n ≤ c+4*highN j.s) (mem : ∀ q, c ≤ q → q ≤ n → tMem j z a N D i q)
    (sw : switch j.A.h (pt j z (spot j D i)) (date a c)) (a0 : tAge j z a D i c = 0) (w0 : tWait j z a D i c = 132) :
    tAge j z a D i n = 0 ∧ ∃ K c', 132 ≤ tWait j z a D i n+K ∧ c ≤ c' ∧ c' ≤ n ∧
      switch j.A.h (pt j z (spot j D i)) (date a c') ∧ c+K*lowN j.s ≤ c' := by
  induction n, cn using Nat.le_induction with
  | base => exact ⟨a0,0,c,by omega,le_rfl,le_rfl,sw,by omega⟩
  | succ n cn ih =>
    obtain ⟨age,K,c',wt,cc,cn',sw',far⟩ := ih (by omega) (by omega) fun q x y => mem q x (by omega)
    have x := mem n cn (by omega)
    have y := mem (n+1) (by omega) le_rfl
    obtain ⟨k0,kQ⟩ := spot_in (j := j) (D := D) x.1
    by_cases st : j.A.h (pt j z (spot j D i)) (date a (n+1)) = j.A.h (pt j z (spot j D i)) (date a n)
    · refine ⟨?_,K,c',?_,cc,by omega,sw',far⟩
      · rw [← age]
        unfold tAge cellAt atCell
        rw [st]
      · unfold tWait at wt ⊢
        rw [st]
        exact wt
    have S := sites _ k0 kQ
    have gap := S.spaced (by omega : n+1 ≤ N) cn' sw' (step_switch st) x.2.2.live
    have small : K ≤ 4 := by
      by_contra big
      have := Nat.mul_le_mul_right (lowN j.s) (show 5 ≤ K by omega)
      have := ratio j.s
      have := low_pos j.s
      omega
    obtain ⟨u,r,same⟩ := R.watched.follows k0 kQ (by omega : n+1 ≤ N) st y.2.2.live
    have f : Follows (j.readControl (pt j z (spot j D i)) u) (j.cell (j.A.h (pt j z (spot j D i)) (date a (n+1)))).2 :=
      j.physical (atTime j.A.h u) _ _ r.called
    have g : (j.readControl (pt j z (spot j D i)) u).center.2.kind = .member := ((claim_congr same).mpr x.2.2).1
    have hc : (cells (j.readControl (pt j z (spot j D i)) u)).center = cellAt j z a D i n := by
      change atCell j.A ⟨pt j z (spot j D i),u⟩ = atCell j.A ⟨pt j z (spot j D i),date a n⟩
      unfold atCell
      rw [same]
    have wr : (j.readControl (pt j z (spot j D i)) u).center.2.marchWait.val = tWait j z a D i n := by
      change (j.cell (j.A.h (pt j z (spot j D i)) u)).2.marchWait.val = _
      rw [same]
      rfl
    have U := (Twelve.stages j.s).2
    have c0 : (cellAt j z a D i n).age.val = 0 := age
    have low : (cells (j.readControl (pt j z (spot j D i)) u)).center.age.val < j.s.U-1 := by rw [hc,c0]; omega
    have step : c+(K+1)*lowN j.s ≤ n+1 := by rw [Nat.succ_mul]; omega
    rcases plain_march f g y.2.2.1 low (by rw [hc]; exact V.cold i n x) with ⟨one,_⟩|⟨_,ag,wn⟩
    · omega
    · have new : tAge j z a D i (n+1) = (cells (j.readControl (pt j z (spot j D i)) u)).center.age.val := ag
      rw [hc,c0] at new
      have wn' : tWait j z a D i (n+1) = _ := wn
      refine ⟨new,K+1,n+1,?_,by omega,le_rfl,step_switch st,step⟩
      rw [wn']
      split_ifs <;> omega

/-- **A converted member is young.** -/
theorem young4 (sites : ∀ k : ℤ, 0 ≤ k → k < j.s.Q → Site j (pt j z k) a N) (late : highN j.s ≤ m) (mn : m ≤ n)
    (near : n ≤ m+4*highN j.s+1) (nN : n ≤ N) (full : ∀ q, m ≤ q → q ≤ n → tArm j z a N D i q ∨ tMem j z a N D i q)
    (x : tArm j z a N D i m) (y : tMem j z a N D i n) : tAge j z a D i n = 0 := by
  -- the date of the conversion
  have turn : ∀ n, m ≤ n → n ≤ N → (∀ q, m ≤ q → q ≤ n → tArm j z a N D i q ∨ tMem j z a N D i q) → tMem j z a N D i n →
      ∃ c, m ≤ c ∧ c < n ∧ tArm j z a N D i c ∧ tMem j z a N D i (c+1) := by
    intro n mn
    induction n, mn using Nat.le_induction with
    | base => exact fun _ _ y => (one x y).elim
    | succ n mn ih =>
      intro nN full y
      rcases full n mn (by omega) with h|h
      · exact ⟨n,mn,by omega,h,y⟩
      · obtain ⟨c,x1,x2,x3⟩ := ih (by omega) (fun q a b => full q a (by omega)) h
        exact ⟨c,x1,by omega,x3⟩
  obtain ⟨c,mc,cn,xc,yc⟩ := turn n mn nN full y
  obtain ⟨k0,kQ⟩ := spot_in (j := j) (D := D) x.1
  have mem : ∀ q, c+1 ≤ q → q ≤ n → tMem j z a N D i q := by
    intro q cq
    induction q, cq using Nat.le_induction with
    | base => exact fun _ => yc
    | succ q cq ih =>
      intro qn
      exact (full (q+1) (by omega) qn).resolve_left (R.stays (by omega) (ih (by omega)))
  have ch : j.A.h (pt j z (spot j D i)) (date a (c+1)) ≠ j.A.h (pt j z (spot j D i)) (date a c) :=
    fun e => xc.2.2.not_claim ((claim_congr e).mp yc.2.2)
  have lv := yc.2.2.live
  obtain ⟨u,r,same⟩ := R.watched.follows k0 kQ (by omega : c+1 ≤ N) ch lv
  have xu : armAt j z D (spot j D i) u := (armAt_congr same).mpr xc.2.2
  obtain ⟨_,e⟩ := (mixed_call r k0 kQ (.inl xu) lv).2.1 xu yc.2.2
  have f : Follows (j.readControl (pt j z (spot j D i)) u) (j.cell (j.A.h (pt j z (spot j D i)) (date a (c+1)))).2 :=
    j.physical (atTime j.A.h u) _ _ r.called
  have g : (j.readControl (pt j z (spot j D i)) u).center.2.kind = .growth D := xu.1
  have w0 : tWait j z a D i (c+1) = 132 := by
    unfold tWait
    rw [finish_count f (growth_live g) lv e]
    rfl
  exact (R.fresh_run4 V sites (by omega : c+1 ≤ n) nN (by omega) mem (step_switch ch)
    (R.wait (by omega) (by omega) xc yc).2.1 w0).1

end Row

/-- The rule `armCut` at a clean read: an arm cell finishes only on a read which shows its outer neighbour, if that is an arm cell of the row,
at the last age. -/
def Order (j : Stage p d) (z : ℤ) (a N : ℕ) (D : Bool) : Prop :=
  ∀ i n, i+1 < j.s.Q → n+1 ≤ N → ∀ u, PhysicalRead j.A (pt j z (spot j D i)) u (date a (n+1)) →
    guard j.A.M j.A.h (pt j z (spot j D i)) u true → armAt j z D (spot j D i) u → claim j z (spot j D i) (date a (n+1)) → armAt j z D (spot j D (i+1)) u →
    (atCell j.A ⟨pt j z (spot j D i),u⟩).color = (atCell j.A ⟨pt j z (spot j D (i+1)),u⟩).color →
    (atCell j.A ⟨pt j z (spot j D (i+1)),u⟩).age.val+1 = j.s.U

/-- A member of the row is not pinned. -/
def Cold (j : Stage p d) (z : ℤ) (a N : ℕ) (D : Bool) : Prop :=
  ∀ i n, tMem j z a N D i n → (cellAt j z a D i n).frozen.val = 0

/-- A member of the row is below the last two ages. -/
def Low (j : Stage p d) (z : ℤ) (a N : ℕ) (D : Bool) : Prop :=
  ∀ i n, tMem j z a N D i n → tAge j z a D i n+3 ≤ j.s.U

/-- **A cell which stays live keeps its color.** -/
theorem Watched.hue_step (W : Watched j z a N) (k0 : 0 ≤ k) (kQ : k < j.s.Q) (nN : n+1 ≤ N)
    (l0 : liveAt j z k (date a n)) (l1 : liveAt j z k (date a (n+1))) :
    (atCell j.A ⟨pt j z k,date a (n+1)⟩).color = (atCell j.A ⟨pt j z k,date a n⟩).color := by
  by_cases ch : j.A.h (pt j z k) (date a (n+1)) = j.A.h (pt j z k) (date a n)
  · unfold atCell
    rw [ch]
  obtain ⟨u,r,same⟩ := W.follows k0 kQ nN ch l1
  have f : Follows (j.readControl (pt j z k) u) (j.cell (j.A.h (pt j z k) (date a (n+1)))).2 :=
    j.physical (atTime j.A.h u) _ _ r.called
  have hc : (cells (j.readControl (pt j z k) u)).center = atCell j.A ⟨pt j z k,date a n⟩ := by
    change atCell j.A ⟨pt j z k,u⟩ = atCell j.A ⟨pt j z k,date a n⟩
    unfold atCell
    rw [same]
  have lu : liveAt j z k u := by
    unfold liveAt
    rw [same]
    exact l0
  have l : (j.readControl (pt j z k) u).center.2.kind.live := lu
  have lv : (j.cell (j.A.h (pt j z k) (date a (n+1)))).2.kind.live := l1
  obtain ⟨_,h⟩ := f.survivor l lv
  have head := f.head lv.1
  have col : (j.cell (j.A.h (pt j z k) (date a (n+1)))).2.repair.color =
      (cells (j.readControl (pt j z k) u)).center.color := by
    rcases h with ⟨_,eq⟩|⟨_,_,eq⟩
    · rw [eq] at head
      exact (congrArg Head.color head :)
    · rw [eq] at head
      exact (congrArg Head.color head :)
  rw [hc] at col
  exact col

/-- **A cell which stays live keeps its two colours**, the logical one if it is an arm cell. -/
theorem Watched.hold_step (W : Watched j z a N) (k0 : 0 ≤ k) (kQ : k < j.s.Q) (nN : n+1 ≤ N)
    (l0 : liveAt j z k (date a n)) (l1 : liveAt j z k (date a (n+1))) :
    held (atCell j.A ⟨pt j z k,date a n⟩) (atCell j.A ⟨pt j z k,date a (n+1)⟩) := by
  by_cases ch : j.A.h (pt j z k) (date a (n+1)) = j.A.h (pt j z k) (date a n)
  · unfold atCell
    rw [ch]
    exact ⟨rfl,fun m => ⟨m,rfl⟩⟩
  refine ⟨W.hue_step k0 kQ nN l0 l1,?_⟩
  obtain ⟨u,r,same⟩ := W.follows k0 kQ nN ch l1
  have f : Follows (j.readControl (pt j z k) u) (j.cell (j.A.h (pt j z k) (date a (n+1)))).2 :=
    j.physical (atTime j.A.h u) _ _ r.called
  have hc : (cells (j.readControl (pt j z k) u)).center = atCell j.A ⟨pt j z k,date a n⟩ := by
    change atCell j.A ⟨pt j z k,u⟩ = atCell j.A ⟨pt j z k,date a n⟩
    unfold atCell
    rw [same]
  have l : (j.readControl (pt j z k) u).center.2.kind.live := by
    change liveAt j z k u
    unfold liveAt
    rw [same]
    exact l0
  have lv : (j.cell (j.A.h (pt j z k) (date a (n+1)))).2.kind.live := l1
  intro m
  rw [← hc]
  exact ink_kept f l lv m

/-- An arm cell had the same two colours one date before. -/
theorem Watched.tone_step (W : Watched j z a N) (k0 : 0 ≤ k) (kQ : k < j.s.Q) (nN : n+1 ≤ N)
    (l0 : liveAt j z k (date a n)) (l1 : armAt j z D k (date a (n+1))) :
    tone (atCell j.A ⟨pt j z k,date a (n+1)⟩) = tone (atCell j.A ⟨pt j z k,date a n⟩) := by
  have h := W.hold_step k0 kQ nN l0 l1.live
  exact Prod.ext h.1 (h.2 (l1.1 ▸ along_growth D)).2

/-- Two linked positions are a contact of the row. -/
theorem tSib.touch (_ : i+1 < j.s.Q) (x : tMem j z a N D i n) (y : tMem j z a N D (i+1) n) (h : tSib j z a D i n) :
    touch j z a n (if D then spot j D i else spot j D (i+1)) := by
  have sn := spot_next j D i
  cases D
  · simp only [Bool.false_eq_true,ite_false]
    have e : spot j false (i+1)+1 = spot j false i := by
      rw [sn]
      simp only [sign,Bool.false_eq_true,ite_false]
      ring
    refine ⟨y.2.2,by rw [e]; exact x.2.2,?_⟩
    change siblings (atCell j.A ⟨pt j z (spot j false (i+1)),date a n⟩)
      (atCell j.A ⟨Gap15.near j.A (pt j z (spot j false (i+1))) true,date a n⟩) true
    have sb := spot_back j false i
    simp only [Bool.not_false] at sb
    rw [near_mate,sb]
    exact Thirteen.swap _ _ false h
  · simp only [ite_true]
    have e : spot j true i+1 = spot j true (i+1) := by
      rw [sn]
      simp only [sign,ite_true]
    refine ⟨x.2.2,by rw [e]; exact y.2.2,?_⟩
    change siblings (atCell j.A ⟨pt j z (spot j true i),date a n⟩)
      (atCell j.A ⟨Gap15.near j.A (pt j z (spot j true i)) true,date a n⟩) true
    rw [near_mate,spot_mate]
    exact h

namespace Clean

theorem first (C : Clean j z a N) (MN : M ≤ N) : Clean j z a M :=
  ⟨C.fund,C.warm,fun k k0 kQ v lo h => C.tests k k0 kQ v lo (h.trans (date_le.mpr MN))⟩

theorem sight (C : Clean j z a N) (Cd : Cold j z a N D) : Sight j z a N D :=
  ⟨fun i n iQ nN => C.sight_clear D i n iQ nN,Cd⟩

variable (C : Clean j z a N) (R : Row j z a N D) (Cd : Cold j z a N D) (Qt : Hush j z a N D) (Lw : Low j z a N D)
include C R Cd Qt

omit Qt in
theorem walk : Walk (highN j.s) j.s.U j.s.Q N (tLead j D) (tArm j z a N D) (tMem j z a N D) (tAge j z a D) :=
  ⟨fun _ _ _ late nN x y low => R.walk (C.sight Cd) late nN x y low⟩

theorem knit : Knit (highN j.s) (3*highN j.s) j.s.U j.s.Q N (tLead j D) (tArm j z a N D) (tMem j z a N D) (tAge j z a D)
    (tSib j z a D) :=
  ⟨fun _ _ iQ x y lo hi => R.arms iQ x y lo hi,fun _ _ iQ x y y0 old => R.seam iQ x y y0 old,
    fun _ _ iQ x y L => R.pair iQ x y L,
    fun _ _ _ _ late mn near nN full x y => R.young4 (C.sight Cd) C.rowsites late mn (by omega) nN full x y,
    fun i n iQ late nN full _ lost => by
      obtain ⟨m,mn,h⟩ := R.die (C.sight Cd) Qt C.rowsites iQ (by omega) nN full lost
      exact ⟨m,by omega,h⟩⟩

include Lw

/-- **No cell of the row is lost, and neighbouring members are layered.** From a full linked arm over five upper dwells. -/
theorem layered {s : ℕ} (sH : 7*highN j.s ≤ s)
    (fill : ∀ i, i < j.s.Q → ∀ m, m ≤ s+15*highN j.s → tArm j z a N D i m)
    (link : ∀ i, i+1 < j.s.Q → ∀ m, s ≤ m → m ≤ s+15*highN j.s →
      tAge j z a D (i+1) m ≤ tAge j z a D i m ∧ tAge j z a D i m ≤ tAge j z a D (i+1) m+1) :
    ∀ n, n ≤ N → (∀ i, i < j.s.Q → tArm j z a N D i n ∨ tMem j z a N D i n) ∧
      (s ≤ n → ∀ i, i+1 < j.s.Q → Joint j.s.U (tArm j z a N D) (tMem j z a N D) (tAge j z a D) i n ∧
        (tMem j z a N D i n → tMem j z a N D (i+1) n → Lay (tLead j D) (tAge j z a D) i n)) := by
  have H1 : 1 ≤ highN j.s := (low_pos j.s).trans_le (low_high j.s)
  exact (turn R (C.sight Cd) Qt).layered (C.walk R Cd) (C.knit R Cd Qt) H1 (by omega)
    (fun i iQ m h => fill i iQ m (by omega)) (fun i iQ m sm h => link i iQ m sm (by omega))
    fun i n _ _ x => Lw i n x

/-- **A claim of the row stays a claim.** -/
theorem stays {s : ℕ} (sH : 7*highN j.s ≤ s)
    (fill : ∀ i, i < j.s.Q → ∀ m, m ≤ s+15*highN j.s → tArm j z a N D i m)
    (link : ∀ i, i+1 < j.s.Q → ∀ m, s ≤ m → m ≤ s+15*highN j.s →
      tAge j z a D (i+1) m ≤ tAge j z a D i m ∧ tAge j z a D i m ≤ tAge j z a D (i+1) m+1)
    (k0 : 0 ≤ k) (kQ : k < j.s.Q) (mn : m ≤ n) (nN : n ≤ N) (h : claim j z k (date a m)) : claim j z k (date a n) := by
  obtain ⟨i,iQ,rfl⟩ := spot_onto (j := j) k0 kQ D
  exact ((turn R (C.sight Cd) Qt).settled (fun q qN => (C.layered R Cd Qt Lw sH fill link q qN).1 i iQ) nN mn
    ⟨iQ,by omega,h⟩).2.2

/-- **A row of claims is whole at once.** -/
theorem whole_now {s : ℕ} (sH : 7*highN j.s ≤ s)
    (fill : ∀ i, i < j.s.Q → ∀ m, m ≤ s+15*highN j.s → tArm j z a N D i m)
    (link : ∀ i, i+1 < j.s.Q → ∀ m, s ≤ m → m ≤ s+15*highN j.s →
      tAge j z a D (i+1) m ≤ tAge j z a D i m ∧ tAge j z a D i m ≤ tAge j z a D (i+1) m+1)
    (sn : s ≤ n) (nN : n ≤ N) (all : ∀ k : ℤ, 0 ≤ k → k < j.s.Q → claim j z k (date a n)) : whole j z a n := by
  have key : ∀ i, i+1 < j.s.Q → touch j z a n (if D then spot j D i else spot j D (i+1)) := by
    intro i iQ
    obtain ⟨k0,kQ⟩ := spot_in (j := j) (D := D) (show i < j.s.Q by omega)
    obtain ⟨l0,lQ⟩ := spot_in (j := j) (D := D) iQ
    have x : tMem j z a N D i n := ⟨by omega,nN,all _ k0 kQ⟩
    have y : tMem j z a N D (i+1) n := ⟨iQ,nN,all _ l0 lQ⟩
    exact tSib.touch iQ x y (R.pair iQ x y (((C.layered R Cd Qt Lw sH fill link n nN).2 sn i iQ).2 x y))
  intro k k0 kQ
  cases D
  · have h := key ((j.s.Q:ℤ)-2-k).toNat (by omega)
    simp only [Bool.false_eq_true,ite_false,spot] at h
    rwa [show (j.s.Q:ℤ)-1-(((j.s.Q:ℤ)-2-k).toNat+1:ℕ) = k by omega] at h
  · have h := key k.toNat (by omega)
    simp only [ite_true,spot] at h
    rwa [show ((k.toNat:ℕ):ℤ) = k by omega] at h

end Clean

end
end Gacs.Paper.SteadyBirth
