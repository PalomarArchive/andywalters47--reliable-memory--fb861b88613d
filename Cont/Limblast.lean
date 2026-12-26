module

public import Cont.Limb

/-! **A full young arm lasts.** `limbFull`: all pitches 1..Q of the chain hold arm cells over growAt with layered ages, and the
root is linked as long as the first arm cell is not over linkAt, 2Q before the end of the period.

`Outside` lists what the calls of the arm need from outside the chain: no member offer beyond the last pitch, no due order to
extend over an arm cell, no retire bit, no expired residence, and a standing root.

`limb_calm`: no read of a full chain charges a Die timer. `full_step`: one more date. `arm_lasts`: the chain stays full until one
of its cells is at the last age. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z : ℤ} {a N n m q : ℕ} {D : Bool}

/-- Up to this age of its neighbour the root is linked to the arm. -/
def linkAt (s : Level) : ℕ := s.U-2*s.Q

/-- The chain is full. -/
structure limbFull (j : Stage p d) (z : ℤ) (a : ℕ) (D : Bool) (n : ℕ) : Prop where
  arms : ∀ m, 1 ≤ m → m ≤ j.s.Q → limbArm j z a D m n
  links : ∀ m, 1 ≤ m → m+1 ≤ j.s.Q → limbTouch j z a D m n
  root : limbAge j z a D 1 n ≤ linkAt j.s → limbTouch j z a D 0 n

/-- What the arm needs from outside at date n. -/
structure Outside (j : Stage p d) (z : ℤ) (a : ℕ) (D : Bool) (n : ℕ) : Prop where
  root : limbArm j z a D 1 n → limbAge j z a D 1 n ≤ linkAt j.s → limbRoot j z a D n
  rootOffer : limbFull j z a D n → ¬Seventeen.offer (read (j.readControl (pt j z (pit j D 1)) (date a n))) (!D)
  offer : limbFull j z a D n → ¬Seventeen.offer (read (j.readControl (pt j z (pit j D j.s.Q)) (date a n))) D
  ext : limbFull j z a D n → ∀ m, 1 ≤ m → m ≤ j.s.Q → limbArm j z a D m n → ∀ dir g, ¬dueExt (j.readControl (pt j z (pit j D m)) (date a n)) dir g
  plain : ∀ m, 1 ≤ m → m ≤ j.s.Q → limbArm j z a D m n → (limb j z a D m n).doomed = false
  fresh : ∀ m, 1 ≤ m → m ≤ j.s.Q → limbArm j z a D m n →
    ¬(j.readControl (pt j z (pit j D m)) (date a n)).center.2.expired

theorem pit_end (j : Stage p d) (D : Bool) : pit j D j.s.Q = endAddr j.s D := by
  cases D <;> simp [pit,endAddr]

theorem pit_start (j : Stage p d) (D : Bool) : pit j D 1 = endAddr j.s (!D) := by
  cases D <;> simp [pit,endAddr]

/-- linkAt is below the last ages and over the growth window. -/
theorem link_room (F : funded j.s) : linkAt j.s+400 ≤ j.s.U ∧ stopAt j.s ≤ linkAt j.s := by
  have g1 := grow_place F
  have Q1 := (stages j.s).1
  have e : stopAt j.s = j.s.U-10200000000*j.s.Q := rfl
  unfold linkAt
  omega

/-- A member offer comes from a member. -/
theorem offer_kind {s : Level} {i : Ten.Input (Control.S s)} {dir : Bool} (of : Seventeen.offer (read i) dir) :
    (i.side dir).2.kind = .member := of.1.1

namespace Clean
variable (C : Clean j z a N)
include C

/-- **No read of a full chain is charged**, below the last age. -/
theorem limb_calm (nN : n ≤ N) (F : limbFull j z a D n) (O : Outside j z a D n) (m1 : 1 ≤ m) (mQ : m ≤ j.s.Q)
    (low : limbAge j z a D m n < j.s.U-1) : ¬charged (j.readControl (pt j z (pit j D m)) (date a n)) := by
  have Q2 := two_le j
  have arm := F.arms m m1 mQ
  have g : (j.readControl (pt j z (pit j D m)) (date a n)).center.2.kind = .growth D := arm.1
  have hc : (cells (j.readControl (pt j z (pit j D m)) (date a n))).center = limb j z a D m n := rfl
  have good (m : ℕ) (m1 : 1 ≤ m) (mQ : m ≤ j.s.Q) : limbGood j z a D m n := .inr ⟨m1,F.arms m m1 mQ⟩
  have g0 : growAt j.s ≤ stopAt j.s := Nat.sub_le _ _
  have outer (h : m+1 ≤ j.s.Q) := C.limb_out h nN (limb_link (good m m1 mQ) (good (m+1) (by omega) h) (F.links m m1 h))
  have inner (i : ℕ) (e : m = i+1) (i1 : 1 ≤ i) := C.limb_in (D := D) (m := i) (by omega) nN
    (limb_link (good i i1 (by omega)) (good (i+1) (by omega) (by omega)) (F.links i i1 (by omega)))
  have ix : index (limb j z a D m n).toHead = pit j D m := by
    obtain ⟨k0,kQ⟩ := pit_body (j := j) (D := D) m1 mQ
    change ((limb j z a D m n).addr.val:ℤ)%(j.s.Q:ℤ) = _
    rw [arm.2.1,Int.add_mul_emod_self_right]
    exact Int.emod_eq_of_lt k0 kQ
  refine arm_quiet g ?_ (fun dir => ?_) (fun ⟨_,dir,f,h⟩ => O.ext F m m1 mQ arm dir f h) (O.fresh m m1 mQ arm)
  · refine fun pr => (pressure_cases pr).elim ?_ fun h => h.elim (fun h => low.ne h.1) fun h => not_lt.mpr h.2 arm.2.2
    rintro ⟨_,dir,of⟩
    have mem : ((cells (j.readControl (pt j z (pit j D m)) (date a n))).side dir).kind = .member := offer_kind of
    by_cases e : dir = D
    · subst e
      rcases Nat.lt_or_ge m j.s.Q with h|h
      · rw [(outer h).2] at mem
        exact Kind.noConfusion (mem.symm.trans (F.arms (m+1) (by omega) h).1)
      · obtain rfl : m = j.s.Q := by omega
        exact O.offer F of
    · obtain rfl : dir = !D := by cases dir <;> cases D <;> simp_all
      rcases Nat.eq_or_lt_of_le m1 with h|h
      · subst h
        exact O.rootOffer F of
      · obtain ⟨i,rfl⟩ : ∃ i, m = i+1 := ⟨m-1,by omega⟩
        rw [(inner i rfl (by omega)).2] at mem
        exact Kind.noConfusion (mem.symm.trans (F.arms i (by omega) (by omega)).1)
  · rw [hc]
    by_cases e : dir = D
    · subst e
      rcases le_or_gt (limbAge j z a dir m n) (stopAt j.s) with old|old
      · exact .inr (.inr (.inl ⟨.inr arm.1,.inr ⟨arm.2.2,old⟩⟩))
      rcases Nat.lt_or_ge m j.s.Q with h|h
      · obtain ⟨adj,sd⟩ := outer h
        refine .inl ⟨⟨adj,?_⟩,fun c => ?_⟩
        · rw [sd]; exact limb_link (good m m1 mQ) (good (m+1) (by omega) h) (F.links m m1 h)
        · rw [sd] at c
          have h1 : (limb j z a dir (m+1) n).age.val = 0 := c.1
          have h2 := (F.arms (m+1) (by omega) h).2.2
          unfold limbAge at h2
          omega
      · obtain rfl : m = j.s.Q := by omega
        exact .inr (.inr (.inr (.inl ⟨⟨dir,arm.1⟩,old,ix.trans (pit_end j dir)⟩)))
    · obtain rfl : dir = !D := by cases dir <;> cases D <;> simp_all
      rcases Nat.eq_or_lt_of_le m1 with h|h
      · subst h
        rcases le_or_gt (limbAge j z a D 1 n) (linkAt j.s) with old|old
        · have rt := O.root arm old
          have link := limb_link (m := 0) (.inl ⟨rfl,rt⟩) (good 1 le_rfl mQ) (F.root old)
          obtain ⟨adj,sd⟩ := C.limb_in (D := D) (m := 0) mQ nN link
          refine .inl ⟨⟨adj,?_⟩,fun _ => ?_⟩
          · rw [sd]; exact Thirteen.swap _ _ D link
          · rw [sd]; exact rt.1
        · exact .inr (.inr (.inr (.inl ⟨⟨D,arm.1⟩,(link_room C.fund).2.trans_lt old,ix.trans (pit_start j D)⟩)))
      · obtain ⟨i,rfl⟩ : ∃ i, m = i+1 := ⟨m-1,by omega⟩
        obtain ⟨adj,sd⟩ := inner i rfl (by omega)
        refine .inl ⟨⟨adj,?_⟩,fun c => ?_⟩
        · rw [sd]
          exact Thirteen.swap _ _ D (limb_link (good i (by omega) (by omega)) (good (i+1) m1 mQ) (F.links i (by omega) mQ))
        · rw [sd] at c
          have h1 : (limb j z a D i n).age.val = 0 := c.1
          have h2 := (F.arms i (by omega) (by omega)).2.2
          unfold limbAge at h2
          omega

/-- **One more date of a full chain.** -/
theorem full_step (nN : n+1 ≤ N) (late : 3*highN j.s ≤ n)
    (F : ∀ q, q ≤ n → n ≤ q+2*highN j.s → limbFull j z a D q) (O : ∀ q, q ≤ n+1 → n ≤ q+2*highN j.s → Outside j z a D q)
    (low : ∀ m, 1 ≤ m → m ≤ j.s.Q → ∀ q, q ≤ n → n ≤ q+2*highN j.s → limbAge j z a D m q < j.s.U-1) :
    limbFull j z a D (n+1) := by
  have H1 : 1 ≤ highN j.s := (low_pos j.s).trans_le (low_high j.s)
  have L1 := low_pos j.s
  have Q2 := two_le j
  have g1 := grow_place C.fund
  have F0 := F n le_rfl (by omega)
  have live (m : ℕ) (m1 : 1 ≤ m) (mQ : m ≤ j.s.Q) : (limb j z a D m (n+1)).kind.live := by
    by_contra lost
    obtain ⟨k0,kQ⟩ := pit_body (j := j) (D := D) m1 mQ
    have S := C.site (show -1 ≤ pit j D m by omega) (show pit j D m ≤ j.s.Q by omega)
    have good (q : ℕ) (qn : q ≤ n) (nq : n ≤ q+2*highN j.s) : limbGood j z a D m q := .inr ⟨m1,(F q qn nq).arms m m1 mQ⟩
    obtain ⟨u,qu,uq,ch⟩ := S.fate nN (m := n-2*highN j.s) (q := n-2*highN j.s) (fun r _ y => (good r y (by omega)).live) lost
      (fun u e t => by
        have t' : Gap15.terminal (j.cell (j.A.h (pt j z (pit j D m)) u)).2.repair.toActor := t
        rw [e] at t'
        rcases t'.2 with dm|⟨g,_⟩
        · exact Bool.noConfusion (((O n (by omega) (by omega)).plain m m1 mQ (F0.arms m m1 mQ)).symm.trans dm)
        · exact Kind.noConfusion ((show (limb j z a D m n).kind = .germ from g).symm.trans (F0.arms m m1 mQ).1))
      le_rfl (by omega) (by omega)
    obtain ⟨r,qr,rq,_,st⟩ := grid_of (j := j) qu uq
    rw [read_same st] at ch
    exact C.limb_calm (by omega) (F r (by omega) (by omega)) (O r (by omega) (by omega)) m1 mQ (low m m1 mQ r (by omega) (by omega)) ch
  have arms (m : ℕ) (m1 : 1 ≤ m) (mQ : m ≤ j.s.Q) : limbArm j z a D m (n+1) := by
    have x := F0.arms m m1 mQ
    obtain ⟨h1,h2,_,h4⟩ := C.limb_step mQ (by omega) nN (.inr ⟨m1,x⟩) (live m m1 mQ) (low m m1 mQ n le_rfl (by omega))
    refine ⟨h1.trans x.1,by rw [h2]; exact x.2.1,?_⟩
    have := x.2.2
    rcases h4 with e|⟨e,_⟩ <;> omega
  refine ⟨arms,fun m m1 mQ => ?_,fun old => ?_⟩
  · exact C.touch_step mQ (by omega) nN (fun q qn nq => .inr ⟨m1,(F q qn (by omega)).arms m m1 (by omega)⟩)
      (fun q qn nq => .inr ⟨by omega,(F q qn (by omega)).arms (m+1) (by omega) mQ⟩) (fun q qn nq => (F q qn (by omega)).links m m1 mQ)
      (.inr ⟨m1,arms m m1 (by omega)⟩) (.inr ⟨by omega,arms (m+1) (by omega) mQ⟩) (fun q qn nq => low m m1 (by omega) q qn (by omega)) (by omega)
  · have down (q : ℕ) (qn : q ≤ n) (nq : n < q+highN j.s) : limbAge j z a D 1 q ≤ linkAt j.s := by
      have h := C.limb_mono (D := D) (m := 1) (by omega) (show highN j.s ≤ q by omega) (show q ≤ n+1 by omega) nN
        (fun i x y => .inr ⟨le_rfl,by
          rcases Nat.eq_or_lt_of_le y with e|e
          · rw [e]; exact arms 1 le_rfl (by omega)
          · exact (F i (by omega) (by omega)).arms 1 le_rfl (by omega)⟩)
        (fun i x y => low 1 le_rfl (by omega) i (by omega) (by omega))
      exact h.trans old
    have near (q : ℕ) (qn : q ≤ n) (nq : n < q+highN j.s) : limbAge j z a D 0 q ≤ linkAt j.s+1 := by
      have : limbAge j z a D 0 q ≤ limbAge j z a D 1 q+1 := ((F q qn (by omega)).root (down q qn nq)).2.1
      have := down q qn nq
      omega
    refine C.touch_step (m := 0) (by omega) (by omega) nN (fun q qn nq => .inl ⟨rfl,(O q (by omega) (by omega)).root ((F q qn (by omega)).arms 1 le_rfl (by omega)) (down q qn nq)⟩)
      (fun q qn nq => .inr ⟨le_rfl,(F q qn (by omega)).arms 1 le_rfl (by omega)⟩) (fun q qn nq => (F q qn (by omega)).root (down q qn nq))
      (.inl ⟨rfl,(O (n+1) le_rfl (by omega)).root (arms 1 le_rfl (by omega)) old⟩) (.inr ⟨le_rfl,arms 1 le_rfl (by omega)⟩)
      (fun q qn nq => ?_) (fun _ q qn nq => ?_)
    · have := near q qn nq; have := link_room C.fund; omega
    · have := near q qn nq; have := link_room C.fund; omega

/-- The chain was full on [s,n), with no cell at the last age. -/
def limbRun (j : Stage p d) (z : ℤ) (a : ℕ) (D : Bool) (s n : ℕ) : Prop :=
  ∀ i, s ≤ i → i < n → limbFull j z a D i ∧ ∀ m, 1 ≤ m → m ≤ j.s.Q → limbAge j z a D m i < j.s.U-1

/-- **A full young arm lasts until one of its cells is at the last age.** What it needs from outside at a date may be proved from
the run up to that date. -/
theorem arm_lasts {s : ℕ} (late : highN j.s ≤ s) (full : ∀ q, s ≤ q → q ≤ s+2*highN j.s → limbFull j z a D q)
    (sn : s ≤ n) (nN : n ≤ N) (O : ∀ q, s ≤ q → q ≤ n → limbRun j z a D s q → Outside j z a D q)
    (low : ∀ m, 1 ≤ m → m ≤ j.s.Q → ∀ q, s ≤ q → q < n → limbAge j z a D m q < j.s.U-1) : limbFull j z a D n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases le_or_gt n (s+2*highN j.s) with h|h
    · exact full n sn h
    obtain ⟨r,rfl⟩ : ∃ r, n = r+1 := ⟨n-1,by omega⟩
    have F : ∀ q, s ≤ q → q ≤ r → limbFull j z a D q := fun q sq qr => ih q (by omega) sq (by omega) (fun i x y => O i x (by omega))
      fun m m1 mQ i x y => low m m1 mQ i x (by omega)
    exact C.full_step nN (by omega) (fun q qr rq => F q (by omega) qr)
      (fun q x y => O q (by omega) (by omega) fun i si iq => ⟨F i si (by omega),fun m m1 mQ => low m m1 mQ i si (by omega)⟩)
      fun m m1 mQ q x y => low m m1 mQ q (by omega) (by omega)

end Clean
end
end Gacs.Paper.SteadyBirth
