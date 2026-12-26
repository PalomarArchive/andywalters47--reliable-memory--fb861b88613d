module

public import Cont.Unspent
public import Cont.Lineage
public import Cont.Alone

/-! **The chain of a full young arm.** The body of z has the pitches 0..Q-1. An arm toward D fills it from the root, the
end member of the row beside it. `limb j z a D m n` is the cell at the pitch number m of this chain at date n: m = 0 is
the root, m = 1..Q are the pitches of the body in the direction D. In contrast to `Turned` the arm cells may be of any age
over growAt, and the root is part of the chain.

`limb_step`: one date of a cell which does not finish: its age stays, or goes one up on a read of the last H dates.
`touch_step`: two neighbours with layered ages at the last H dates are layered at the next date. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

section call
variable {s : Level} {i : Ten.Input (Control.S s)} {d : Control.D s}

/-- **A live call which is no Finish** keeps kind, address and color, and moves the age by a March step at most. -/
theorem call_age (f : Follows i d) (l : i.center.2.kind.live) (lv : d.kind.live) (no : ¬ending i)
    (cold : i.center.2.kind = .member → (cells i).center.frozen.val = 0) :
    d.kind = i.center.2.kind ∧ d.repair.addr = (cells i).center.addr ∧ d.repair.color = (cells i).center.color ∧
      (d.repair.age.val = (cells i).center.age.val ∨
        (d.repair.age.val = (cells i).center.age.val+1 ∧ mayMarch (cells i))) := by
  rcases (f.survivor l lv).2 with ⟨_,eq⟩|⟨e,_⟩
  · have head := f.head lv.1
    rw [eq] at head
    have age : d.repair.age = ageOut i := congrArg Head.age head
    rw [ageOut,ite_eq_right (fun g => g.2 (cold g.1))] at age
    refine ⟨(congrArg Head.kind head :),(congrArg Head.addr head :),(congrArg Head.color head :),?_⟩
    unfold movement at age
    rcases march_cases (cells i) i.center.2.marchWait with ⟨_,M,e⟩|⟨_,e,_⟩
    · rw [e] at age
      exact .inr ⟨by rw [age]; exact (plus_age M.2.1).1,M⟩
    · rw [e] at age
      exact .inl (congrArg Fin.val age)
  · exact (no e).elim

/-- **An arm cell keeps its logical colour.** -/
theorem call_ink (f : Follows i d) (l : i.center.2.kind.live) (lv : d.kind.live) (arm : Thirteen.along d.kind) :
    d.core.val.dominant = i.center.2.core.val.dominant := by
  have nm : d.kind ≠ .member := fun h => member_off_arm (h ▸ arm)
  have ng : d.kind ≠ .germ := fun h => germ_off_arm (h ▸ arm)
  obtain ⟨x,e⟩ := f.on lv.1
  have kd := f.kind
  have c : d.core.val.dominant = (change i).core.val.dominant := by
    rw [e]
    unfold put
    split <;> rfl
  rw [kd] at lv nm ng
  rw [c]
  have ch : change i = living i := by unfold change; rw [ite_eq_right l.1,ite_eq_right l.2]
  rw [ch] at lv nm ng ⊢
  cases t : timerOut i with
  | none =>
    have q : living i = retired i i.center.2.death := by unfold living; rw [t]
    rw [q] at lv
    exact (lv.2 rfl).elim
  | some w =>
    by_cases en : ending i
    · have q : living i = finish i w := by unfold living; rw [t]; exact ite_eq_left en
      rw [q] at lv nm
      by_cases te : terminal i
      · have q' : finish i w = retired i ⟨true,w.wait⟩ := ite_eq_left te
        rw [q'] at lv
        exact (lv.2 rfl).elim
      · have q' : finish i w = ⟨finishCore i,w,i.center.2.passive,(controlStep i).1⟩ := ite_eq_right te
        rw [q'] at nm
        exact (nm rfl).elim
    · have q : living i = proceed i w := by unfold living; rw [t]; exact ite_eq_right en
      rw [q] at nm ng ⊢
      have c1 : i.center.2.kind ≠ .member := nm
      have c2 : i.center.2.sprout.kind ≠ .germ := ng
      change dominantStep i = _
      unfold dominantStep
      dsimp only
      rw [ite_eq_left c2,ite_eq_right (fun h : Control.decision i => c1 h.2.2),ite_eq_right c1]
      rfl

end call

variable {p : Design} {d : ℝ} {j : Stage p d} {z : ℤ} {a N n m q : ℕ} {D : Bool}

/-- The pitch of number m of the chain. -/
def pit (j : Stage p d) (D : Bool) (m : ℕ) : ℤ := if D then (m:ℤ)-1 else (j.s.Q:ℤ)-m

theorem pit_mate (j : Stage p d) (D : Bool) (m : ℕ) : mate (pit j D m) D = pit j D (m+1) := by
  cases D <;> simp only [pit,mate,Bool.false_eq_true,ite_false,ite_true] <;> push_cast <;> ring

theorem pit_back (j : Stage p d) (D : Bool) (m : ℕ) : mate (pit j D (m+1)) (!D) = pit j D m := by
  cases D <;> simp only [pit,mate,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true] <;> push_cast <;> ring

theorem pit_next (j : Stage p d) (D : Bool) (m : ℕ) : pit j D (m+1) = pit j D m+sign D := by
  cases D <;> simp only [pit,sign,Bool.false_eq_true,ite_false,ite_true] <;> push_cast <;> ring

theorem pit_in (mQ : m ≤ j.s.Q) : -1 ≤ pit j D m ∧ pit j D m ≤ j.s.Q := by
  cases D <;> simp only [pit,Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem pit_body (m1 : 1 ≤ m) (mQ : m ≤ j.s.Q) : 0 ≤ pit j D m ∧ pit j D m < j.s.Q := by
  cases D <;> simp only [pit,Bool.false_eq_true,ite_false,ite_true] <;> omega

/-- The cell of number m at date n. -/
def limb (j : Stage p d) (z : ℤ) (a : ℕ) (D : Bool) (m n : ℕ) : Thirteen.Cell j.s := atCell j.A ⟨pt j z (pit j D m),date a n⟩

def limbAge (j : Stage p d) (z : ℤ) (a : ℕ) (D : Bool) (m n : ℕ) : ℕ := (limb j z a D m n).age.val

/-- Number m holds an arm cell over growAt with its address. -/
def limbArm (j : Stage p d) (z : ℤ) (a : ℕ) (D : Bool) (m n : ℕ) : Prop :=
  (limb j z a D m n).kind = .growth D ∧ (limb j z a D m n).addr.val = pit j D m+sign D*j.s.Q ∧
    growAt j.s < limbAge j z a D m n

/-- Number 0 holds the root: a member with the end address, not frozen, with the flag set. In its growth ages it has kept its logical colour. -/
def limbRoot (j : Stage p d) (z : ℤ) (a : ℕ) (D : Bool) (n : ℕ) : Prop :=
  (limb j z a D 0 n).kind = .member ∧ (limb j z a D 0 n).addr.val = pit j D 0+sign D*j.s.Q ∧
    (limb j z a D 0 n).growing D = true ∧ (limb j z a D 0 n).frozen.val = 0 ∧
    ∀ i, i+1 = n → growAt j.s < limbAge j z a D 0 i → (limb j z a D 0 n).dominant = (limb j z a D 0 i).dominant

/-- The numbers m and m+1 have layered ages, one color and one logical color. -/
def limbTouch (j : Stage p d) (z : ℤ) (a : ℕ) (D : Bool) (m n : ℕ) : Prop :=
  limbAge j z a D (m+1) n ≤ limbAge j z a D m n ∧ limbAge j z a D m n ≤ limbAge j z a D (m+1) n+1 ∧
    (limb j z a D m n).color = (limb j z a D (m+1) n).color ∧ (limb j z a D m n).dominant = (limb j z a D (m+1) n).dominant

/-- What two neighbours of the chain need besides the layered ages to be siblings. -/
def limbGood (j : Stage p d) (z : ℤ) (a : ℕ) (D : Bool) (m n : ℕ) : Prop :=
  (m = 0 ∧ limbRoot j z a D n) ∨ (1 ≤ m ∧ limbArm j z a D m n)

theorem limbGood.kind (g : limbGood j z a D m n) :
    (limb j z a D m n).kind = .member ∨ (limb j z a D m n).kind = .growth D := by
  rcases g with ⟨rfl,g⟩|⟨_,g⟩
  · exact .inl g.1
  · exact .inr g.1

theorem limbGood.live (g : limbGood j z a D m n) : (limb j z a D m n).kind.live := by
  rcases g.kind with e|e <;> rw [e] <;> exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩

theorem limbGood.addr (g : limbGood j z a D m n) : (limb j z a D m n).addr.val = pit j D m+sign D*j.s.Q := by
  rcases g with ⟨rfl,g⟩|⟨_,g⟩
  · exact g.2.1
  · exact g.2.1

theorem limb_ahead (gx : limbGood j z a D m n) (gy : limbGood j z a D (m+1) n) :
    ahead (limb j z a D m n) (limb j z a D (m+1) n) := by
  have ax := gx.addr
  have ay := gy.addr
  have Q2 := two_le j
  generalize limb j z a D m n = x at ax ⊢
  generalize limb j z a D (m+1) n = y at ay ⊢
  unfold Thirteen.ahead centerDist center
  cases D <;> simp only [pit,sign,Bool.false_eq_true,ite_false,ite_true] at ax ay <;> push_cast at ay
  · rw [abs_of_nonpos (by omega),abs_of_nonpos (by omega)]; omega
  · rw [abs_of_nonneg (by omega),abs_of_nonneg (by omega)]; omega

/-- **Layered neighbours are siblings.** -/
theorem limb_link (gx : limbGood j z a D m n) (gy : limbGood j z a D (m+1) n)
    (t : limbTouch j z a D m n) : siblings (limb j z a D m n) (limb j z a D (m+1) n) D := by
  have gk : (limb j z a D (m+1) n).kind = .growth D := by
    rcases gy with ⟨h,_⟩|⟨_,h⟩
    · omega
    · exact h.1
  have nx : (limb j z a D m n).kind ≠ .germ := by rcases gx.kind with e|e <;> rw [e] <;> exact fun h => Kind.noConfusion h
  have ny : (limb j z a D (m+1) n).kind ≠ .germ := by rw [gk]; exact fun h => Kind.noConfusion h
  refine ⟨gx.live,gy.live,.inl ⟨.inl ⟨limb_ahead gx gy,t.1,t.2.1⟩,?_,⟨fun c => (nx c).elim,fun c => (ny c).elim⟩,?_,?_⟩,
    t.2.2.1,fun c => (nx c).elim⟩
  · rw [gx.addr,gy.addr,pit_next]; ring
  · refine ⟨fun km _ => ⟨?_,t.2.2.2⟩,fun al _ => ⟨?_,t.2.2.2⟩⟩
    · rcases gx with ⟨rfl,g⟩|⟨_,g⟩
      · exact g.2.2.1
      · exact Kind.noConfusion (km.symm.trans g.1)
    · rcases gx.kind with e|e
      · rw [e] at al; exact (member_off_arm al).elim
      · exact e.trans gk.symm
  · refine ⟨fun km _ => Kind.noConfusion (km.symm.trans gk),fun _ al => ⟨?_,t.2.2.2.symm⟩⟩
    rcases gx.kind with e|e
    · rw [e] at al; exact (member_off_arm al).elim
    · exact gk.trans e.symm

namespace Clean
variable (C : Clean j z a N)
include C

/-- A call of number m sees number m+1. -/
theorem limb_out (mQ : m+1 ≤ j.s.Q) (qN : q ≤ N) (link : siblings (limb j z a D m q) (limb j z a D (m+1) q) D) :
    (j.readControl (pt j z (pit j D m)) (date a q)).adjacent D = true ∧
      (cells (j.readControl (pt j z (pit j D m)) (date a q))).side D = limb j z a D (m+1) q := by
  obtain ⟨k0,kQ⟩ := pit_in (j := j) (D := D) (show m ≤ j.s.Q by omega)
  have pc : j.contact (pt j z (pit j D m)) D (date a q) := by
    change siblings (atCell j.A ⟨pt j z (pit j D m),date a q⟩) (atCell j.A ⟨Gap15.near j.A (pt j z (pit j D m)) D,date a q⟩) D
    rw [near_mate,pit_mate]
    exact link
  obtain ⟨adj,sd⟩ := sees pc (C.no_shadow (by omega) (by omega) qN)
  exact ⟨adj,by rw [sd,near_mate,pit_mate]; rfl⟩

/-- A call of number m+1 sees number m. -/
theorem limb_in (mQ : m+1 ≤ j.s.Q) (qN : q ≤ N) (link : siblings (limb j z a D m q) (limb j z a D (m+1) q) D) :
    (j.readControl (pt j z (pit j D (m+1))) (date a q)).adjacent (!D) = true ∧
      (cells (j.readControl (pt j z (pit j D (m+1))) (date a q))).side (!D) = limb j z a D m q := by
  obtain ⟨k0,kQ⟩ := pit_in (j := j) (D := D) mQ
  have pc : j.contact (pt j z (pit j D (m+1))) (!D) (date a q) := by
    change siblings (atCell j.A ⟨pt j z (pit j D (m+1)),date a q⟩)
      (atCell j.A ⟨Gap15.near j.A (pt j z (pit j D (m+1))) (!D),date a q⟩) (!D)
    rw [near_mate,pit_back]
    exact Thirteen.swap _ _ D link
  obtain ⟨adj,sd⟩ := sees pc (C.no_shadow (by omega) (by omega) qN)
  exact ⟨adj,by rw [sd,near_mate,pit_back]; rfl⟩

/-- **One date of a cell of the chain which stays live and is not at the last age.** -/
theorem limb_step (mQ : m ≤ j.s.Q) (late : highN j.s ≤ n) (nN : n+1 ≤ N) (g : limbGood j z a D m n)
    (lv : (limb j z a D m (n+1)).kind.live) (low : limbAge j z a D m n < j.s.U-1) :
    (limb j z a D m (n+1)).kind = (limb j z a D m n).kind ∧ (limb j z a D m (n+1)).addr = (limb j z a D m n).addr ∧
      (limb j z a D m (n+1)).color = (limb j z a D m n).color ∧
      (limbAge j z a D m (n+1) = limbAge j z a D m n ∨
        (limbAge j z a D m (n+1) = limbAge j z a D m n+1 ∧ ∃ q, q ≤ n ∧ n < q+highN j.s ∧
          limb j z a D m q = limb j z a D m n ∧ mayMarch (cells (j.readControl (pt j z (pit j D m)) (date a q))))) := by
  obtain ⟨k0,kQ⟩ := pit_in (j := j) (D := D) mQ
  by_cases ch : j.A.h (pt j z (pit j D m)) (date a (n+1)) = j.A.h (pt j z (pit j D m)) (date a n)
  · have e : limb j z a D m (n+1) = limb j z a D m n := by unfold limb atCell; rw [ch]
    unfold limbAge
    rw [e]
    exact ⟨rfl,rfl,rfl,.inl rfl⟩
  obtain ⟨u,r,same⟩ := (C.site k0 kQ).follows nN ch lv
  obtain ⟨q,qn,nq,st⟩ := read_date r late
  have f : Follows (j.readControl (pt j z (pit j D m)) u) (j.cell (j.A.h (pt j z (pit j D m)) (date a (n+1)))).2 :=
    j.physical (atTime j.A.h u) _ _ r.called
  have hc : (cells (j.readControl (pt j z (pit j D m)) u)).center = limb j z a D m n := by
    change atCell j.A ⟨pt j z (pit j D m),u⟩ = atCell j.A ⟨pt j z (pit j D m),date a n⟩
    unfold atCell
    rw [same]
  have hq : limb j z a D m q = limb j z a D m n := by rw [← hc]; exact (cell_same st).symm
  have l : (j.readControl (pt j z (pit j D m)) u).center.2.kind.live := by
    have := g.live; rw [← hc] at this; exact this
  have no : ¬ending (j.readControl (pt j z (pit j D m)) u) := fun e => by
    have h : (cells (j.readControl (pt j z (pit j D m)) u)).center.age.val = j.s.U-1 := e.1
    rw [hc] at h
    exact low.ne h
  have cold : (j.readControl (pt j z (pit j D m)) u).center.2.kind = .member →
      (cells (j.readControl (pt j z (pit j D m)) u)).center.frozen.val = 0 := fun km => by
    have km' : (cells (j.readControl (pt j z (pit j D m)) u)).center.kind = .member := km
    rw [hc] at km' ⊢
    rcases g with ⟨rfl,g⟩|⟨_,g⟩
    · exact g.2.2.2.1
    · exact Kind.noConfusion (km'.symm.trans g.1)
  obtain ⟨h1,h2,h3,h4⟩ := call_age f l lv no cold
  have k1 : (j.readControl (pt j z (pit j D m)) u).center.2.kind = (limb j z a D m n).kind := congrArg (fun c => c.kind) hc
  rw [hc] at h2 h3 h4
  refine ⟨h1.trans k1,h2,h3,h4.imp id fun h => ⟨h.1,q,qn,nq,hq,?_⟩⟩
  rw [← read_same st]
  exact h.2

/-- An arm cell of the chain keeps its logical colour. -/
theorem limb_ink (m1 : 1 ≤ m) (mQ : m ≤ j.s.Q) (nN : n+1 ≤ N) (g : limbGood j z a D m n) (g' : limbGood j z a D m (n+1)) :
    (limb j z a D m (n+1)).dominant = (limb j z a D m n).dominant := by
  obtain ⟨k0,kQ⟩ := pit_in (j := j) (D := D) mQ
  by_cases ch : j.A.h (pt j z (pit j D m)) (date a (n+1)) = j.A.h (pt j z (pit j D m)) (date a n)
  · unfold limb atCell; rw [ch]
  obtain ⟨u,r,same⟩ := (C.site k0 kQ).follows nN ch g'.live
  have f : Follows (j.readControl (pt j z (pit j D m)) u) (j.cell (j.A.h (pt j z (pit j D m)) (date a (n+1)))).2 :=
    j.physical (atTime j.A.h u) _ _ r.called
  have hc : (cells (j.readControl (pt j z (pit j D m)) u)).center = limb j z a D m n := by
    change atCell j.A ⟨pt j z (pit j D m),u⟩ = atCell j.A ⟨pt j z (pit j D m),date a n⟩
    unfold atCell
    rw [same]
  have l : (j.readControl (pt j z (pit j D m)) u).center.2.kind.live := by
    have := g.live; rw [← hc] at this; exact this
  have gk : (limb j z a D m (n+1)).kind = .growth D := by
    rcases g' with ⟨h,_⟩|⟨_,h⟩
    · omega
    · exact h.1
  refine (call_ink f l g'.live (by
    rw [show (j.cell (j.A.h (pt j z (pit j D m)) (date a (n+1)))).2.kind = .growth D from gk]
    cases D <;> simp [Thirteen.along])).trans ?_
  exact congrArg (fun c : Thirteen.Cell j.s => c.dominant) hc

/-- The outer neighbour has caught up when a cell of the chain marches. -/
theorem limb_gate_out (mQ : m+1 ≤ j.s.Q) (qN : q ≤ N) (gx : limbGood j z a D m q) (gy : limbGood j z a D (m+1) q)
    (t : limbTouch j z a D m q) (M : mayMarch (cells (j.readControl (pt j z (pit j D m)) (date a q))))
    (deep : m = 0 → limbAge j z a D 0 q+105 < j.s.U) : limbAge j z a D m q ≤ limbAge j z a D (m+1) q := by
  have link := limb_link gx gy t
  obtain ⟨adj,sd⟩ := C.limb_out mQ qN link
  have hc : (cells (j.readControl (pt j z (pit j D m)) (date a q))).center = limb j z a D m q := rfl
  rcases M.2.2 D adj (by rw [sd]; exact link) with h|h
  · rw [sd,hc] at h
    exact plus_outer (limb_ahead gx gy) M.2.1 h
  · rcases gx with ⟨rfl,g⟩|⟨_,g⟩
    · have h5 : j.s.U ≤ limbAge j z a D 0 q+105 := h.2.2.2.1
      have := deep rfl
      omega
    · exact Kind.noConfusion (h.1.symm.trans g.1)

/-- The inner neighbour is ahead when a cell of the chain marches. -/
theorem limb_gate_in (mQ : m+1 ≤ j.s.Q) (qN : q ≤ N) (gx : limbGood j z a D m q) (gy : limbGood j z a D (m+1) q)
    (t : limbTouch j z a D m q) (M : mayMarch (cells (j.readControl (pt j z (pit j D (m+1))) (date a q)))) :
    limbAge j z a D (m+1) q+1 ≤ limbAge j z a D m q := by
  have link := limb_link gx gy t
  obtain ⟨adj,sd⟩ := C.limb_in mQ qN link
  have hc : (cells (j.readControl (pt j z (pit j D (m+1))) (date a q))).center = limb j z a D (m+1) q := rfl
  have gk : (limb j z a D (m+1) q).kind = .growth D := by
    rcases gy with ⟨h,_⟩|⟨_,h⟩
    · omega
    · exact h.1
  have old : growAt j.s < limbAge j z a D (m+1) q := by
    rcases gy with ⟨h,_⟩|⟨_,h⟩
    · omega
    · exact h.2.2
  rcases M.2.2 (!D) adj (by rw [sd]; exact Thirteen.swap _ _ D link) with h|h
  · rw [sd,hc] at h
    rcases plus_inner (limb_ahead gx gy) M.2.1 h with e|⟨e,_⟩
    · exact e
    · have := t.1
      unfold limbAge at this old
      omega
  · exact Kind.noConfusion (h.1.symm.trans gk)

/-- The ages of a cell of the chain do not go down. -/
theorem limb_mono (mQ : m ≤ j.s.Q) (late : highN j.s ≤ q) (qn : q ≤ n) (nN : n ≤ N)
    (g : ∀ i, q ≤ i → i ≤ n → limbGood j z a D m i) (low : ∀ i, q ≤ i → i < n → limbAge j z a D m i < j.s.U-1) :
    limbAge j z a D m q ≤ limbAge j z a D m n := by
  induction n, qn using Nat.le_induction with
  | base => exact le_rfl
  | succ n qn ih =>
    have h := ih (by omega) (fun i x y => g i x (by omega)) (fun i x y => low i x (by omega))
    rcases (C.limb_step mQ (by omega) nN (g n qn (by omega)) (g (n+1) (by omega) le_rfl).live (low n qn (by omega))).2.2.2 with e|⟨e,_⟩
    · omega
    · omega

/-- **The layered ages last for one more date.** -/
theorem touch_step (mQ : m+1 ≤ j.s.Q) (late : 2*highN j.s ≤ n) (nN : n+1 ≤ N)
    (gx : ∀ q, q ≤ n → n < q+highN j.s → limbGood j z a D m q) (gy : ∀ q, q ≤ n → n < q+highN j.s → limbGood j z a D (m+1) q)
    (t : ∀ q, q ≤ n → n < q+highN j.s → limbTouch j z a D m q)
    (lx : limbGood j z a D m (n+1)) (ly : limbGood j z a D (m+1) (n+1))
    (low : ∀ q, q ≤ n → n < q+highN j.s → limbAge j z a D m q < j.s.U-1)
    (deep : m = 0 → ∀ q, q ≤ n → n < q+highN j.s → limbAge j z a D 0 q+105 < j.s.U) : limbTouch j z a D m (n+1) := by
  have H1 : 1 ≤ highN j.s := (low_pos j.s).trans_le (low_high j.s)
  have tn := t n le_rfl (by omega)
  have lowy : ∀ q, q ≤ n → n < q+highN j.s → limbAge j z a D (m+1) q < j.s.U-1 := fun q x y =>
    lt_of_le_of_lt (t q x y).1 (low q x y)
  obtain ⟨_,_,cx,sx⟩ := C.limb_step (by omega) (by omega) nN (gx n le_rfl (by omega)) lx.live (low n le_rfl (by omega))
  obtain ⟨_,_,cy,sy⟩ := C.limb_step mQ (by omega) nN (gy n le_rfl (by omega)) ly.live (lowy n le_rfl (by omega))
  have col : (limb j z a D m (n+1)).color = (limb j z a D (m+1) (n+1)).color := by rw [cx,cy]; exact tn.2.2.1
  have ink : (limb j z a D m (n+1)).dominant = (limb j z a D (m+1) (n+1)).dominant := by
    refine Eq.trans ?_ (tn.2.2.2.trans (C.limb_ink (by omega) mQ nN (gy n le_rfl (by omega)) ly).symm)
    rcases Nat.eq_zero_or_pos m with rfl|m1
    · rcases lx with ⟨_,h⟩|⟨h,_⟩
      · refine h.2.2.2.2 n rfl ?_
        rcases gy n le_rfl (by omega) with ⟨h,_⟩|⟨_,h⟩
        · omega
        · exact h.2.2.trans_le tn.1
      · omega
    · exact C.limb_ink m1 (by omega) nN (gx n le_rfl (by omega)) lx
  have hx : limbAge j z a D m (n+1) = limbAge j z a D m n ∨
      (limbAge j z a D m (n+1) = limbAge j z a D m n+1 ∧ limbAge j z a D m n ≤ limbAge j z a D (m+1) n) := by
    refine sx.imp id fun ⟨e,q,qn,nq,same,M⟩ => ⟨e,?_⟩
    have h := C.limb_gate_out mQ (by omega) (gx q qn nq) (gy q qn nq) (t q qn nq) M fun h => deep h q qn nq
    have mo := C.limb_mono mQ (by omega) qn (by omega) (fun i x y => gy i y (by omega)) (fun i x y => lowy i (by omega) (by omega))
    have e2 : limbAge j z a D m q = limbAge j z a D m n := congrArg (fun c => c.age.val) same
    omega
  have hy : limbAge j z a D (m+1) (n+1) = limbAge j z a D (m+1) n ∨
      (limbAge j z a D (m+1) (n+1) = limbAge j z a D (m+1) n+1 ∧ limbAge j z a D (m+1) n+1 ≤ limbAge j z a D m n) := by
    refine sy.imp id fun ⟨e,q,qn,nq,same,M⟩ => ⟨e,?_⟩
    have h := C.limb_gate_in mQ (by omega) (gx q qn nq) (gy q qn nq) (t q qn nq) M
    have mo := C.limb_mono (m := m) (by omega) (by omega) qn (by omega) (fun i x y => gx i y (by omega)) (fun i x y => low i (by omega) (by omega))
    have e2 : limbAge j z a D (m+1) q = limbAge j z a D (m+1) n := congrArg (fun c => c.age.val) same
    omega
  have t1 := tn.1
  have t2 := tn.2.1
  refine ⟨?_,?_,col,ink⟩ <;> omega

end Clean
end
end Gacs.Paper.SteadyBirth
