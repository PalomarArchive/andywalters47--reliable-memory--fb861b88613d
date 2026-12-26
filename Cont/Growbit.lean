module

public import Cont.Channels
public import Cont.Turned25
public import Cont.Armlink

/-! **The retire bit of a growth cell is off.** A growth cell copies the growing flag and the retire bit of its giver, and keeps both. The
giver advertised growth: its flag is on, and its bit is off. So late in a clean strip every growth cell above the gap carries no
retire bit. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

/-- The growing flag toward D is on and the retire bit is off. -/
def flagged {s : Level} (d : Control.D s) (D : Bool) : Prop := d.core.val.growing D = true ∧ d.core.val.doomed = false

section call
variable {s : Level} {i : Ten.Input (Control.S s)} {d : Control.D s} {D : Bool}

/-- **A new growth cell copies the flag and the bit of its giver.** -/
theorem arm_copy (act : Follows i d) (prior : i.center.2.kind = .latent) (new : d.kind = .growth D) :
    d.core.val.growing = (i.side (!D)).2.core.val.growing ∧ d.core.val.doomed = (i.side (!D)).2.core.val.doomed := by
  have live : d.kind.live := by simp [new,Kind.live]
  have ng : d.kind ≠ .germ := by simp [new]
  have nm : d.kind ≠ .member := by simp [new]
  obtain ⟨b,c,k,rule,_,read,pos,ok,eq⟩ := act.nongerm prior live ng
  have zz : d.kind = c := congrArg (fun y : Cell s => y.kind) eq
  subst c
  obtain ⟨m,tag,take⟩ := rule.2.2.resolve_left fun h => nm h.1
  have same : b = !D := by
    rw [new] at tag
    cases m <;> simp [Fourteen.ext] at tag
    rw [tag,Bool.not_not]
  subst b
  have c1 := congrArg (fun v : Cell s => v.growing) eq
  have c2 := congrArg (fun v : Cell s => v.doomed) eq
  refine ⟨c1,c2.trans ?_⟩
  change (if d.kind = .member then _ else _) = _
  rw [ite_eq_right nm]
  rfl

/-- **A growth cell keeps the flag and the bit.** -/
theorem flag_call (f : Follows i d) (g : i.center.2.kind = .growth D) (g' : d.kind = .growth D) (c : flagged i.center.2 D) :
    flagged d D := by
  have l : i.center.2.kind.live := by simp [g,Kind.live]
  have lv : d.kind.live := by simp [g',Kind.live]
  have nm : i.center.2.kind ≠ .member := by simp [g]
  have nd : ¬Control.decision i := fun h => nm h.2.2
  refine ⟨?_,plain_call f l lv c.2 nd fun dir h => (nm (grants_inner h).2.1).elim⟩
  obtain ⟨_,h⟩ := f.survivor l lv
  obtain ⟨x,rfl⟩ := f.on lv.1
  rw [put_core]
  change (change i).core.val.growing D = true
  have kd : (change i).kind = .growth D := by rw [put_kind] at g'; exact g'
  rcases h with ⟨_,eq⟩|⟨_,nt,eq⟩
  · rw [eq]
    change (if Control.decision i then _ else if i.center.2.kind = .member then _ else (cells i).center.growing) D = true
    rw [ite_eq_right nd,ite_eq_right nm]
    exact c.1
  · exfalso
    rw [eq] at kd
    exact Kind.noConfusion (show Kind.member = .growth D from kd)

/-- **A member which advertises growth and keeps its flag carries no retire bit.** -/
theorem giver_flag (f : Follows i d) (m : d.kind = .member) (w : d.wish D = .growth D) (gr : d.core.val.growing D = true) :
    d.core.val.doomed = false := by
  have lv : d.kind.live := by simp [m,Kind.live]
  have hf := f
  obtain ⟨x,rfl⟩ := f.on lv.1
  have w' : wishStep i D = .growth D := by
    unfold put at w
    split at w <;> exact w
  have gt : growingTo i D := by
    unfold wishStep at w'
    split_ifs at w' with h1 h2 h3
    exact h3
  have l : i.center.2.kind.live := by
    rcases gt.2.2.2.2.1 with ⟨e|e,_⟩|⟨_,e⟩
    · have : i.center.2.kind = _ := e
      simp [this,Kind.live]
    · have : i.center.2.kind = _ := e
      simp [this,Kind.live]
    · have : i.center.2.kind = _ := e
      simp [this,Kind.live]
  obtain ⟨_,h⟩ := hf.survivor l lv
  rw [put_core] at gr ⊢
  change (change i).core.val.growing D = true at gr
  change (change i).core.val.doomed = false
  rw [put_kind] at m
  change (change i).kind = .member at m
  rcases h with ⟨_,eq⟩|⟨_,nt,eq⟩
  · rw [eq] at gr m ⊢
    have cm : i.center.2.kind = .member := m
    change (if Control.decision i then _ else if i.center.2.kind = .member then _ else (cells i).center.growing) D = true at gr
    change (if Control.decision i then i.center.2.result.doomed else headDoom i) = false
    by_cases dc : Control.decision i
    · rw [ite_eq_left dc] at gr ⊢
      simp only [Bool.and_eq_true,Bool.not_eq_true'] at gr
      exact gr.1
    · rw [ite_eq_right dc] at gr ⊢
      rw [ite_eq_left cm] at gr
      simp only [Bool.and_eq_true,Bool.not_eq_true'] at gr
      exact headDoom_false i gr.1
  · rw [eq] at gr
    exact (Bool.false_ne_true gr).elim

end call

variable {p : Design} {d : ℝ} {j : Stage p d} {z x o k : ℤ} {a N n m n₁ i : ℕ} {lo u : Time} {D : Bool}

/-- **The giver of a new growth cell**, with the copied flags. -/
theorem _root_.Gacs.Paper.SteadyBirth.Ext.Site.flags (S : Ext.Site j x a N) (nN : n+1 ≤ N) (old : ¬Ext.wing j x D (date a n))
    (new : (j.data x (date a (n+1))).kind = .growth D) :
    ∃ u, PhysicalRead j.A x u (date a (n+1)) ∧ Ext.Gives j (Gap15.near j.A x (!D)) D (j.data x (date a (n+1))) u ∧
      ((j.data (Gap15.near j.A x (!D)) u).core.val.doomed = false → flagged (j.data x (date a (n+1))) D) := by
  have wg : Ext.wing j x D (date a (n+1)) := .inr new
  have on := Ext.wing_arm wg
  have ch : j.A.h x (date a (n+1)) ≠ j.A.h x (date a n) := fun e => old (by
    have e' : j.data x (date a (n+1)) = j.data x (date a n) := congrArg (fun z => (j.cell z).2) e
    unfold Ext.wing; rw [←e']; exact wg)
  obtain ⟨u,r,same⟩ := S.follows nN ch on.1
  have call := j.physical (atTime j.A.h u) x _ r.called
  have dark : ¬(atCell j.A ⟨x,u⟩).kind.live := by
    intro l
    have k := (arm_motion call l on.1 on.2).2.1
    refine old ?_
    have e' : j.data x u = j.data x (date a n) := congrArg (fun z => (j.cell z).2) same
    unfold Ext.wing
    rw [←e']
    exact k ▸ wg
  have prior := (j.table S.fund).latent r.called dark on.1
  obtain ⟨see,live,ng,place,age,wish,grow⟩ := Ext.arm_giver call prior wg
  obtain ⟨_,eq⟩ := Stage.nearby (j := j) (x := x) (t := u) (i := !D) see
  have eq' : ((j.readControl x u).side (!D)).2 = j.data (Gap15.near j.A x (!D)) u := eq
  obtain ⟨c1,c2⟩ := arm_copy call prior new
  refine ⟨u,r,⟨?_,?_,?_,?_,?_,?_⟩,fun h => ⟨?_,?_⟩⟩
  · rw [←eq']; exact live
  · rw [←eq']; exact ng
  · rw [←eq']; exact place
  · rw [←eq']; exact age
  · rw [←eq']; exact wish
  · rw [←eq']; exact grow
  · exact (congrFun c1 D).trans (grow new).1
  · refine c2.trans ?_
    rw [eq']
    exact h

/-- **A row member which advertises growth and keeps its flag carries no retire bit**, from the second upper dwell on. -/
theorem Watched.giver (W : Watched j z a N) (k0 : 0 ≤ k) (kQ : k < j.s.Q) (late : highN j.s ≤ n) (nN : n ≤ N)
    (m : (j.data (pt j z k) (date a n)).kind = .member) (w : (j.data (pt j z k) (date a n)).wish D = .growth D)
    (gr : (j.data (pt j z k) (date a n)).core.val.growing D = true) : (j.data (pt j z k) (date a n)).core.val.doomed = false := by
  by_contra bad
  have key : ∀ q, n ≤ q+highN j.s → q ≤ n → j.A.h (pt j z k) (date a q) = j.A.h (pt j z k) (date a n) := by
    intro q
    induction hr : n-q generalizing q with
    | zero => intro _ h; rw [show q = n by omega]
    | succ r ih =>
      intro h1 h2
      have nx := ih (q+1) (by omega) (by omega) (by omega)
      by_contra ne
      have dt : j.data (pt j z k) (date a (q+1)) = j.data (pt j z k) (date a n) := congrArg (fun z => (j.cell z).2) nx
      have lv : liveAt j z k (date a (q+1)) := by
        change (j.data (pt j z k) (date a (q+1))).kind.live
        rw [dt,m]
        exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩
      obtain ⟨u,r,_⟩ := W.follows k0 kQ (by omega) (fun e => ne (e.symm.trans nx)) lv
      have f : Follows (j.readControl (pt j z k) u) (j.data (pt j z k) (date a (q+1))) := j.physical (atTime j.A.h u) _ _ r.called
      rw [dt] at f
      exact bad (giver_flag f m w gr)
  refine W.moves k0 kQ late nN (fun q h1 h2 => ?_) fun q h1 h2 => (key q h1 h2).trans (key _ (by omega) (by omega)).symm
  change (j.cell (j.A.h (pt j z k) (date a q))).2.kind.live
  rw [key q h1 h2]
  have : (j.cell (j.A.h (pt j z k) (date a n))).2.kind = .member := m
  rw [this]
  exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩

/-- **Late in a clean strip the arm cells above the gap beyond the row z are growth cells with the flag on and no retire bit.** -/
theorem Clean.flags (C : Clean j z a N) (A : armSites j z a N) (dry : j.rimClear z lo (date a N)) (l : lo+j.s.high < date a 0)
    (K : 4096 ≤ j.s.plan.K) (wide : 160000000000000000 ≤ j.s.Q) (late : bareN j ≤ n) (nN : n ≤ N)
    (on : Ext.onAt j (endOf j z D) D a m n) (high : growAt j.s-j.s.Q < Ext.ageAt j (endOf j z D) D a m n) :
    flagged (j.data (Ext.spot j (endOf j z D) D (m:ℤ)) (date a n)) D := by
  have F := C.fund
  have rm := Ext.room F
  have g := grow_place F
  have Q1 := (stages j.s).1
  have H1 : 1 ≤ highN j.s := (low_pos j.s).trans_le (low_high j.s)
  obtain ⟨n₁,l1,l2,low⟩ := C.low_date A dry l K wide (late.trans nN) D
  have E1 : 266*highN j.s ≤ j.s.Q*(266*highN j.s) := Nat.le_mul_of_pos_left _ (by omega)
  have sites := fun k kQ => A D k kQ
  have chan := fun n (nn : n₁ ≤ n) (nN : n ≤ N) => channels_low sites (n₁ := n₁) (by omega) (low n₁ (by omega) le_rfl) nn nN
  have main : ∀ n, n₁ ≤ n → n ≤ N → ∀ m, Ext.onAt j (endOf j z D) D a m n →
      growAt j.s-j.s.Q < Ext.ageAt j (endOf j z D) D a m n → flagged (j.data (Ext.spot j (endOf j z D) D (m:ℤ)) (date a n)) D := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro nn nN m on high
    rcases Nat.eq_or_lt_of_le nn with rfl|nn'
    · exact absurd (low n₁ (by omega) le_rfl m on) (by omega)
    obtain ⟨n,rfl⟩ : ∃ r, n = r+1 := ⟨n-1,by omega⟩
    have gr : (j.data (Ext.spot j (endOf j z D) D (m:ℤ)) (date a (n+1))).kind = .growth D := by
      rcases on.1 with ch|gr
      · exact absurd (chan (n+1) nn nN m on ch) (by omega)
      · exact gr
    have wf := Ext.wing_far on.1
    have wf' := on.2
    have S := sites m (by omega)
    by_cases old : Ext.wing j (Ext.spot j (endOf j z D) D (m:ℤ)) D (date a n)
    · have both : ∀ i, n ≤ i → i ≤ n+1 → arm j (Ext.spot j (endOf j z D) D (m:ℤ)) (date a i) := fun i x y => by
        rcases (by omega : i = n ∨ i = n+1) with rfl|rfl
        · exact Ext.wing_arm old
        · exact Ext.wing_arm on.1
      have ad := (S.keeps (m := n) (n := n+1) (by omega) nN fun i x y => both i x y).1
      have on0 : Ext.onAt j (endOf j z D) D a m n := ⟨old,by
        have ad' : ((j.data (Ext.spot j (endOf j z D) D (m:ℤ)) (date a n)).repair.addr.val:ℤ) =
          (j.data (Ext.spot j (endOf j z D) D (m:ℤ)) (date a (n+1))).repair.addr.val := ad
        rw [ad']; exact on.2⟩
      have S' : Site j (Ext.spot j (endOf j z D) D (m:ℤ)) a N := ⟨S.fund,S.warm,S.tests⟩
      have kd := S'.kind_keep (m := n) (n := n+1) (by omega) nN both
      have gr0 : (j.data (Ext.spot j (endOf j z D) D (m:ℤ)) (date a n)).kind = .growth D := Eq.trans kd gr
      have a1 := Ext.gap_empty sites (by omega) (by omega) on0
      have a2 := S.single nN (Ext.wing_arm old) (Ext.wing_arm on.1)
      have fl := ih n (by omega) (by omega) (by omega) m on0 (by unfold Ext.ageAt at *; omega)
      by_cases st : j.A.h (Ext.spot j (endOf j z D) D (m:ℤ)) (date a (n+1)) = j.A.h (Ext.spot j (endOf j z D) D (m:ℤ)) (date a n)
      · have e : j.data (Ext.spot j (endOf j z D) D (m:ℤ)) (date a (n+1)) = j.data (Ext.spot j (endOf j z D) D (m:ℤ)) (date a n) :=
          congrArg (fun z => (j.cell z).2) st
        rw [e]; exact fl
      obtain ⟨u,r,same⟩ := S.follows nN st (Ext.wing_arm on.1).1
      have f := j.physical (atTime j.A.h u) _ _ r.called
      have e : j.data (Ext.spot j (endOf j z D) D (m:ℤ)) (date a n) =
        (j.readControl (Ext.spot j (endOf j z D) D (m:ℤ)) u).center.2 := congrArg (fun z => (j.cell z).2) same.symm
      rw [e] at fl gr0
      exact flag_call f gr0 gr fl
    · obtain ⟨u,r,gv,copy⟩ := S.flags nN old gr
      refine copy ?_
      obtain ⟨q,q1,q2,_,st⟩ := read_floor r (by omega)
      rw [Ext.spot_in (by omega)] at gv ⊢
      have e : j.data (Ext.spot j (endOf j z D) D ((m-1:ℕ):ℤ)) u = j.data (Ext.spot j (endOf j z D) D ((m-1:ℕ):ℤ)) (date a q) :=
        congrArg (fun z => (j.cell z).2) (st _)
      have lv := gv.live
      have b := gv.body
      have ad := gv.addr
      have wi := gv.wish
      obtain ⟨g1,g2⟩ := gv.grow gr
      rw [e] at lv b ad wi g1 g2 ⊢
      have aw : away j.s D (j.data (Ext.spot j (endOf j z D) D ((m-1:ℕ):ℤ)) (date a q)).repair.addr.val = (m:ℤ)-1 := by
        rw [ad,Ext.away_in,on.2]
      have kk := Ext.kin_at (D := D) lv b (by omega)
      rcases Nat.lt_or_ge 1 m with m2|m1
      · have on' : Ext.onAt j (endOf j z D) D a (m-1) q := ⟨kk.1 (by omega),by omega⟩
        have hi : growAt j.s-j.s.Q < Ext.ageAt j (endOf j z D) D a (m-1) q := by
          change growAt j.s < Ext.ageAt j (endOf j z D) D a (m-1) q at g2
          omega
        have q3 : n₁ ≤ q := by
          by_contra! no
          exact absurd (low q (by omega) (by omega) _ on') (by omega)
        exact (ih q (by omega) q3 (by omega) (m-1) on' hi).2
      · obtain rfl : m = 1 := by omega
        have mb := (kk.2 (by omega)).1
        have e0 : Ext.spot j (endOf j z D) D ((1-1:ℕ):ℤ) = pt j z (if D then (j.s.Q:ℤ)-1 else 0) := by
          unfold Ext.spot endOf pt; push_cast; ring
        rw [e0] at mb wi g1 ⊢
        exact C.watched.giver (by split <;> omega) (by split <;> omega) (by omega) (by omega) mb (wi.trans gr) g1
  exact main n (by omega) nN m on high

end
end Gacs.Paper.SteadyBirth
