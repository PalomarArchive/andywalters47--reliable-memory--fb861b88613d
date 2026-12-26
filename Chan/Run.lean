module

public import Chan.Root
public import Cont.RootRow
public import Cont.RootSend
public import Cont.Births
public import Cont.Body

/-! **The first channel wish of the end cell of a standing row.** The row stands, whole at each date, across the turn of its period too
(`Run`). Before the turn T the ages are above `compute`, after it at most `compute`. Then the end cell gets its channel wish at a date v soon after
its age 1, never had it before, and is ready from v on. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Chan
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {D : Design} {δ : ℝ} {j : Stage D δ} {o : ℤ} {lo hi q t u : Time} {n : ℕ} {k : Bool}

/-- A row which is whole at every date, guarded. -/
structure Run (j : Stage D δ) (o : ℤ) (lo hi : Time) : Prop where
  safe : j.pitchGuard o lo hi
  on : ∀ v ∈ Set.Icc lo hi, ∀ k : ℤ, 0 ≤ k → k < j.s.Q → claim j o k v
  link : ∀ v ∈ Set.Icc lo hi, ∀ k : ℤ, 0 ≤ k → k+1 < j.s.Q → j.contact (pt j o k) true v

namespace Run
variable (R : Run j o lo hi)
include R

theorem mem (l : lo ≤ q) (h : q ≤ hi) (on : n < j.s.Q) : (j.cell (j.h (Nineteen.place j.s o n) q)).2.kind = .member :=
  (R.on q ⟨l,h⟩ n (by omega) (by omega)).1

theorem addr (l : lo ≤ q) (h : q ≤ hi) (on : n < j.s.Q) :
    ((j.cell (j.h (Nineteen.place j.s o n) q)).2.core.val.addr.val:ℤ) = n :=
  (R.on q ⟨l,h⟩ n (by omega) (by omega)).2

theorem live (l : lo ≤ q) (h : q ≤ hi) (on : n < j.s.Q) : j.M.L.present (j.h (Nineteen.place j.s o n) q) :=
  (D.present j.n _).mpr fun v => Kind.noConfusion ((R.mem l h on).symm.trans v)

/-- **Every pitch reads its inner siblings.** -/
theorem bound (l : lo ≤ q) (h : q ≤ hi) (on : n < j.s.Q) : Chan.bound (seenAt j o n q) := by
  have g := R.safe n on q ⟨l,h⟩
  have me : member j.A (pt j o n) q := (R.on q ⟨l,h⟩ n (by omega) (by omega)).1
  have ad := R.addr l h on
  have idx : index (cells (seenAt j o n q)).center.toHead = (n:ℤ) := by
    change ((j.cell (j.h (Nineteen.place j.s o n) q)).2.core.val.addr.val:ℤ) % (j.s.Q:ℤ) = n
    rw [ad]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have finish : ∀ r, member j.A (Gap15.near j.A (Nineteen.place j.s o n) r) q → j.contact (Nineteen.place j.s o n) r q →
      paired (cells (seenAt j o n q)) r ∧ ((seenAt j o n q).side r).2.kind = .member := by
    intro r other sib
    have see : (seenAt j o n q).adjacent r ∧ (seenAt j o n q).side r = j.cell (j.A.h (Gap15.near j.A (Nineteen.place j.s o n) r) q) :=
      j.contact_on (r := r) sib.2.2.2.1 me other g
    refine ⟨⟨see.1,?_⟩,?_⟩
    · change siblings _ ((Control.actor ((seenAt j o n q).side r)).toCell) r
      rw [see.2]
      exact sib
    · rw [see.2]
      exact other
  intro r
  cases r
  · rcases Nat.eq_zero_or_pos n with rfl|n0
    · left; exact idx
    · right
      obtain ⟨n,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
      have nb := (j.pitch_next o n).2
      refine finish false (by rw [nb]; exact (R.on q ⟨l,h⟩ n (by omega) (by omega)).1) ?_
      have c := R.link q ⟨l,h⟩ n (by omega) (by omega)
      unfold Stage.contact at c ⊢
      rw [nb]
      change siblings _ (j.occupant (Gap15.near j.A (Nineteen.place j.s o n) true) q) true at c
      rw [(j.pitch_next o n).1] at c
      exact Thirteen.swap _ _ _ c
  · by_cases b : n+1 < j.s.Q
    · right
      have nb := (j.pitch_next o n).1
      exact finish true (by rw [nb]; exact (R.on q ⟨l,h⟩ ((n+1:ℕ):ℤ) (by omega) (by omega)).1) (R.link q ⟨l,h⟩ n (by omega) (by omega))
    · left
      change index (cells (seenAt j o n q)).center.toHead = (j.s.Q:ℤ)-1
      rw [idx]
      omega

/-- Each switch is a call on what stood just before it. -/
theorem call (on : n < j.s.Q) (l : lo+j.M.P.upper ≤ t) (th : t ≤ hi) (sw : switch j.h (Nineteen.place j.s o n) t) :
    ∃ u, lo < u ∧ u < t ∧ t < u+j.M.P.upper ∧
      (∀ w, u ≤ w → w < t → j.h (Nineteen.place j.s o n) w = j.h (Nineteen.place j.s o n) u) ∧
      Control.Follows (seenAt j o n u) (j.cell (j.h (Nineteen.place j.s o n) t)).2 := by
  have pos := j.M.P.pos.trans_le j.M.P.ordered
  have lt : lo < t := (lt_add_of_pos_right _ pos).trans_le l
  have run : MemberRun j.A (Nineteen.place j.s o n) lo hi :=
    ⟨j.ground,lt.le.trans th,fun v h => R.mem h.1 h.2 on,fun v h => R.safe _ on _ h⟩
  obtain ⟨u,rd⟩ := run.read_switch lt th sw
  exact ⟨u,lt_of_add_lt_add_right (l.trans_lt rd.short),rd.before,rd.short,rd.held,j.physical _ _ _ rd.called⟩

theorem last (on : n < j.s.Q) {c : Time} (lc : lo ≤ c) (cq : c+j.M.P.upper ≤ q) (qh : q ≤ hi) :
    ∃ v, c < v ∧ v ≤ q ∧ switch j.h (Nineteen.place j.s o n) v := by
  have up : Fourteen.up j.M j.h (Nineteen.place j.s o n) q := fun u uq h =>
    R.live (lc.trans (le_of_add_le_add_right (cq.trans h))) (uq.trans qh) on
  have ob : Fourteen.observed j.M j.h (Nineteen.place j.s o n) q := fun v vq h =>
    R.safe _ on _ ⟨lc.trans (le_of_add_le_add_right (cq.trans h.le)),vq.trans qh⟩
  obtain ⟨v,vq,qv,sw⟩ := Fourteen.last_switch j.ground.tests up ob (le_add_self.trans cq)
  exact ⟨v,lt_of_add_lt_add_right (cq.trans_lt qv),vq,sw⟩

theorem holds (on : n < j.s.Q) {P : j.L.S → Prop} {c e : Time} (lc : lo ≤ c) (eh : e ≤ hi)
    (step : ∀ t, c < t → t ≤ e → switch j.h (Nineteen.place j.s o n) t → P (j.h (Nineteen.place j.s o n) t))
    (cq : c+j.M.P.upper ≤ q) (qe : q ≤ e) : P (j.h (Nineteen.place j.s o n) q) := by
  obtain ⟨v,cv,vq,sw⟩ := R.last on lc cq (qe.trans eh)
  by_contra no
  obtain ⟨b,vb,bq,sb,nb,_⟩ := Seventeen.firstExit j.ground.regular.right j.ground.regular.finite vq
    (step v cv (vq.trans qe) sw) no
  exact nb (step b (cv.trans vb) (bq.trans qe) sb)

theorem calm (on : n < j.s.Q) (l : lo+2*j.M.P.upper ≤ q) (qh : q ≤ hi) :
    (j.cell (j.h (Nineteen.place j.s o n) q)).2.death.dying = false := by
  refine R.holds on (P := fun z => (j.cell z).2.death.dying = false) (c := lo+j.M.P.upper) (e := hi)
    le_self_add le_rfl (fun t ct th sw => ?_) (by rw [add_assoc,←two_mul]; exact l) qh
  obtain ⟨u,ul,ut,_,_,f⟩ := R.call on ct.le th sw
  exact calm_call f (R.mem ul.le (ut.le.trans th) on) (R.bound ul.le (ut.le.trans th) on) (R.mem (le_self_add.trans ct.le) th on)

/-- What the end cell reads. -/
theorem input (k : Bool) (l : lo+2*j.M.P.upper ≤ q) (qh : q ≤ hi) :
    (front (seenAt j o (endIx j.s k) q)).center.addr.val = endAddr j.s k ∧
      ((seenAt j o (endIx j.s k) q).side (!k)).2.death.dying = false := by
  obtain ⟨on,on',en⟩ := end_on j.s k
  have l' : lo ≤ q := le_self_add.trans l
  refine ⟨?_,?_⟩
  · rw [←en]; exact R.addr l' qh on
  have nb := end_near j o k
  have peer : member j.A (Gap15.near j.A (Nineteen.place j.s o (endIx j.s k)) (!k)) q := by rw [nb]; exact R.mem l' qh on'
  have see := j.contact_at (r := !k) (R.mem l' qh on) peer (R.safe _ on _ ⟨l',qh⟩)
  refine (congrArg (fun v : Control.S j.s => v.2.death.dying) see.2).trans ?_
  rw [nb]
  exact R.calm on' l qh

/-- The age of the end cell. -/
def _root_.Gacs.Paper.SteadyBirth.Chan.endAge (j : Stage D δ) (o : ℤ) (k : Bool) (q : Time) : ℕ :=
  (j.cell (j.h (Nineteen.place j.s o (endIx j.s k)) q)).2.core.val.age.val

/-- A call at a work age writes the wish. -/
theorem word (gap : j.s.compute ≤ growAt j.s) (l : lo+2*j.M.P.upper ≤ q) (qh : q ≤ hi) (a0 : 0 < endAge j o k q)
    (a1 : endAge j o k q ≤ j.s.compute) (b : Bool) {d : Control.D j.s} (f : Control.Follows (seenAt j o (endIx j.s k) q) d) :
    d.kind = .member ∧ Written (b,d) k := by
  have on := (end_on j.s k).1
  have l' : lo ≤ q := le_self_add.trans l
  obtain ⟨ad,ca⟩ := R.input k l qh
  exact root_call b f (R.mem l' qh on) (R.bound l' qh on) ad a0 a1 gap ca

/-- **The first channel wish.** -/
theorem first_wish (gap : j.s.compute ≤ growAt j.s) {T T₁ : Time} (loT : lo+3*j.M.P.upper < T) (TT : T ≤ T₁) (room : T₁+j.M.P.upper ≤ hi)
    (old : ∀ q, lo ≤ q → q < T → j.s.compute < endAge j o k q) (new : ∀ q, T ≤ q → q ≤ hi → endAge j o k q ≤ j.s.compute)
    (mono : ∀ q q', T ≤ q → q ≤ q' → q' ≤ hi → endAge j o k q ≤ endAge j o k q') (one : 0 < endAge j o k T₁) :
    ∃ v, T ≤ v ∧ v ≤ T₁+j.M.P.upper ∧
      (∀ q, lo+3*j.M.P.upper ≤ q → q < v → (Control.actor (j.cell (j.h (Nineteen.place j.s o (endIx j.s k)) q))).wish k ≠ .channel k) ∧
      (∀ q, v ≤ q → q ≤ hi → Ready (j.cell (j.h (Nineteen.place j.s o (endIx j.s k)) q)) k) ∧
      ∀ q, v ≤ q → q ≤ hi → ∀ d, Control.Follows (seenAt j o (endIx j.s k) q) d → d.wish k = .channel k := by
  have on := (end_on j.s k).1
  have pos : 0 < j.M.P.upper := j.M.P.pos.trans_le j.M.P.ordered
  have T1hi : T₁ ≤ hi := le_self_add.trans room
  have three : lo+3*j.M.P.upper = lo+2*j.M.P.upper+j.M.P.upper := by ring
  have l2 : lo ≤ lo+2*j.M.P.upper := le_self_add
  -- a switch after c₀ reads later than two dwells after lo
  have reads : ∀ t, lo+3*j.M.P.upper ≤ t → t ≤ hi → switch j.h (Nineteen.place j.s o (endIx j.s k)) t →
      ∃ u, lo+2*j.M.P.upper < u ∧ u < t ∧ (∀ w, u ≤ w → w < t → endAge j o k w = endAge j o k u) ∧
        Control.Follows (seenAt j o (endIx j.s k) u) (j.cell (j.h (Nineteen.place j.s o (endIx j.s k)) t)).2 := by
    intro t l h sw
    obtain ⟨u,_,ut,short,held,f⟩ := R.call on ((add_le_add le_rfl (le_mul_of_one_le_left zero_le (by norm_num))).trans l) h sw
    refine ⟨u,lt_of_add_lt_add_right (three ▸ l.trans_lt short),ut,fun w a b => ?_,f⟩
    unfold endAge
    rw [held w a b]
  let W := fun z : j.L.S => ¬(Control.actor (j.cell z)).wish k = .channel k
  -- no wish before T
  have none : ∀ t, lo+j.M.P.upper ≤ t → t ≤ T → switch j.h (Nineteen.place j.s o (endIx j.s k)) t →
      W (j.h (Nineteen.place j.s o (endIx j.s k)) t) := by
    intro t l h sw w
    have th : t ≤ hi := h.trans (TT.trans T1hi)
    obtain ⟨u,ul,ut,_,_,f⟩ := R.call on l th sw
    have m := R.mem ul.le (ut.le.trans th) on
    have a := wish_age (i := seenAt j o (endIx j.s k) u) (j.cell (j.h (Nineteen.place j.s o (endIx j.s k)) t)).1 f
      (by change (j.cell (j.h (Nineteen.place j.s o (endIx j.s k)) u)).2.kind.live; rw [m]; exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩) w
    exact absurd a.2 (not_le.mpr (old u ul.le (ut.trans_le h)))
  -- the wish which follows the age 1
  obtain ⟨t₁,l₁,h₁,s₁⟩ := R.last on (q := T₁+j.M.P.upper) (le_self_add.trans (loT.le.trans TT)) le_rfl room
  have writes : ∀ t, T ≤ t → t ≤ hi → switch j.h (Nineteen.place j.s o (endIx j.s k)) t → ∀ c, T ≤ c → c < t → 0 < endAge j o k c →
      Written (j.cell (j.h (Nineteen.place j.s o (endIx j.s k)) t)) k := by
    intro t l h sw c Tc ct c0
    obtain ⟨u,ul,ut,held,f⟩ := reads t (loT.le.trans l) h sw
    have e := held (max u c) (le_max_left _ _) (max_lt ut ct)
    have m := mono c (max u c) Tc (le_max_right _ _) ((max_lt ut ct).le.trans h)
    have a := new (max u c) (Tc.trans (le_max_right _ _)) ((max_lt ut ct).le.trans h)
    exact (R.word gap ul.le (ut.le.trans h) (by omega) (by omega) _ f).2
  have w₁ : ¬W (j.h (Nineteen.place j.s o (endIx j.s k)) t₁) := fun h => h (writes t₁ (TT.trans l₁.le) (h₁.trans room) s₁ T₁ TT l₁ one).wish
  -- no wish at the start
  have start : W (j.h (Nineteen.place j.s o (endIx j.s k)) (lo+3*j.M.P.upper)) :=
    R.holds on (P := W) (c := lo+2*j.M.P.upper) (e := T) l2 (TT.trans T1hi)
      (fun t l h sw => none t ((add_le_add le_rfl (le_mul_of_one_le_left zero_le (by norm_num))).trans l.le) h sw) three.ge loT.le
  obtain ⟨v,cv,vt,sv,nv,before⟩ := Seventeen.firstExit j.ground.regular.right j.ground.regular.finite
    ((loT.le.trans TT).trans l₁.le) start w₁
  have vh : v ≤ hi := vt.trans (h₁.trans room)
  have Tv : T < v := by
    by_contra! h
    exact nv (none v ((add_le_add le_rfl (le_mul_of_one_le_left zero_le (by norm_num))).trans cv.le) h sv)
  obtain ⟨u,ul,uv,_,f⟩ := reads v cv.le vh sv
  have ul' : lo ≤ u := l2.trans ul.le
  have m := R.mem ul' (uv.le.trans vh) on
  have a := wish_age (i := seenAt j o (endIx j.s k) u) (j.cell (j.h (Nineteen.place j.s o (endIx j.s k)) v)).1 f
    (by change (j.cell (j.h (Nineteen.place j.s o (endIx j.s k)) u)).2.kind.live; rw [m]; exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩)
    (not_not.mp nv)
  have Tu : T ≤ u := by
    by_contra! h
    exact absurd a.2 (not_le.mpr (old u ul' h))
  have first : Written (j.cell (j.h (Nineteen.place j.s o (endIx j.s k)) v)) k := (R.word gap ul.le (uv.le.trans vh) a.1 a.2 _ f).2
  have all : ∀ q, v ≤ q → q ≤ hi → Written (j.cell (j.h (Nineteen.place j.s o (endIx j.s k)) q)) k := by
    intro q vq qh
    by_contra no
    obtain ⟨b,vb,bq,sb,nb,_⟩ := Seventeen.firstExit (P := fun z => Written (j.cell z) k) j.ground.regular.right j.ground.regular.finite vq first no
    exact nb (writes b (Tv.le.trans vb.le) (bq.trans qh) sb u Tu (uv.trans vb) a.1)
  have low : ∀ q, v ≤ q → q ≤ hi → 0 < endAge j o k q := fun q vq qh => Nat.lt_of_lt_of_le a.1 (mono u q Tu (uv.le.trans vq) qh)
  have lov : ∀ q, v ≤ q → lo+2*j.M.P.upper ≤ q := fun q vq => ((ul.le.trans uv.le).trans vq)
  refine ⟨v,Tv.le,vt.trans h₁,fun q l h => before q l h,fun q vq qh => (all q vq qh).ready ?_ (low q vq qh) (new q (Tv.le.trans vq) qh),
    fun q vq qh d f => (R.word gap (lov q vq) qh (low q vq qh) (new q (Tv.le.trans vq) qh) false f).2.raw⟩
  have m := R.mem (l2.trans (lov q vq)) qh on
  rw [m]
  exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩

#print axioms first_wish

end Run
end
end Gacs.Paper.SteadyBirth.Chan
