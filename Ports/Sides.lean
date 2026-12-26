module

public import Ports.Ready
public import Ports.Sender
public import Alternating23.Middle

/-! CLAUDE_1, 24 December 2026. §§10.4, 18, 19.5, 20.2. **How many samples a side can lose.** A sample is good for a side if
the colony shown there when it begins lets all its cells send until it ends, or if nobody is shown there while it lasts.
On a stretch without strikes at most three samples of a side fail, and only one of two stretches can lose the third,
since a new letter comes into sight at most once so early in the task. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon
open Stage Stage.Pending
open WorkBand.Cycle
variable {g : Goal} {j : MachineStage g} {e : j.Task} {k : Bool} {o p : ℤ} {a b c d s t w T : Time}
  {lo hi : ℕ → Time} {r m : ℕ}

/-- The colony based at `o` is the one shown on side `k`. -/
def Shown (e : j.Task) (k : Bool) (o : ℤ) (t : Time) : Prop :=
  Ten.nearSide j.s.next.B e.x k o ∧ j.U.L.present (decoded j.r j.h o t)

theorem Shown.support (h : Shown e k o t) : ∃ c v, v ≤ t ∧ t < v+2*halfRead j.s ∧ Nineteen.supported j.r j.h o c v := by
  obtain ⟨v,l,⟨z,cur,_⟩,_⟩ := Nineteen.actual j.r j.h j.gridline h.2
  have near := l.2.1
  rw [two_halves,←two_mul] at near
  exact ⟨z,v,l.1,near,cur.1⟩

theorem soon_open (init : j.startBirth) (h : MailTime.soon g j e t) : t ∈ Set.Ioo e.u e.v :=
  ⟨h.1,(Alternating23.within h).trans_le (MailTime.home_dwell g j e init)⟩

/-- One colony on a side. -/
theorem Shown.unique (init : j.startBirth) (time : MailTime.soon g j e t) (one : Shown e k o t) (two : Shown e k p t) :
    o = p := by
  have date := soon_open init time
  have me : j.U.L.present (decoded j.r j.h e.x t) :=
    (beforeNext j e ⟨date.1.le,date.2⟩).symm ▸ e.event.2.1
  have h := (Nineteen.regular j.r j.h j.gridline).legal t
  have a1 : e.x < o → e.x+(j.s.next.B:ℤ) ≤ o := h e.x o me one.2
  have a2 : e.x < p → e.x+(j.s.next.B:ℤ) ≤ p := h e.x p me two.2
  have a3 : o < e.x → o+(j.s.next.B:ℤ) ≤ e.x := h o e.x one.2 me
  have a4 : p < e.x → p+(j.s.next.B:ℤ) ≤ e.x := h p e.x two.2 me
  have a5 : o < p → o+(j.s.next.B:ℤ) ≤ p := h o p one.2 two.2
  have a6 : p < o → p+(j.s.next.B:ℤ) ≤ o := h p o two.2 one.2
  have u := one.1
  have v := two.1
  cases k <;> simp only [Ten.nearSide,Bool.false_eq_true,ite_false,ite_true] at u v <;> omega

/-- A letter which comes into sight at `s`. -/
structure Fresh (e : j.Task) (k : Bool) (o : ℤ) (s : Time) : Prop where
  shown : Shown e k o s
  soon : MailTime.soon g j e s
  taken : captures j.r j.h o s
  stay : ∀ c, s ≤ c → MailTime.soon g j e c → Shown e k o c

theorem fresh_of (init : j.startBirth) (wide : Twenty.guarded j.r j.h e.x e.a true) (ta : MailTime.soon g j e a)
    (tb : MailTime.soon g j e b) (ab : a ≤ b) (now : Shown e k o b) (old : ¬Shown e k o a) :
    ∃ s, a < s ∧ s ≤ b ∧ Fresh e k o s := by
  have grid := Nineteen.decoded_grid j.r j.h j.gridline
  have right := right_discrete grid
  have finite := finite_discrete grid
  have diff : decoded j.r j.h o b ≠ decoded j.r j.h o a := fun eq => old ⟨now.1,eq ▸ now.2⟩
  obtain ⟨s,sb,stamp,eq,last⟩ := Thirteen.latest right finite o b
  obtain ⟨r,ar,rb,hit⟩ := Thirteen.change_between right ab diff
  have after := ar.trans_le (last r rb hit)
  have date : MailTime.soon g j e s := ⟨ta.1.trans after,sb.trans tb.2⟩
  have alive : j.U.L.present (decoded j.r j.h o s) := eq ▸ now.2
  have safe : protectedReads j.r j.h := fun _ _ =>
    Nineteen.transparent j.r j.h j.gridline j.ground.regular (j.guarded_handover (Assembly.receiver.room g) init)
  have left : e.a ≤ s := (Twenty.first j.r j.h e.event).1.trans date.1.le
  have stop : s ≤ e.a+2*j.s.next.high := (soon_open init date).2.le.trans e.event.2.2.2
  refine ⟨s,after,sb,⟨now.1,alive⟩,date,(capture_at_switch j.r j.h j.gridline alive stamp
    (read_prior j.r j.h safe (MailTime.Floor.guardSide g j e wide now.1) left stop)).1,fun c sc tc => ⟨now.1,?_⟩⟩
  exact (congrArg j.U.L.present (Alternating23.persists init wide now.1 ta tc after.le sc alive (eq ▸ diff))).mpr alive

/-- What a sample needs of one side. -/
def Good (e : j.Task) (k : Bool) (lo hi : ℕ → Time) (r : ℕ) : Prop :=
  (∃ o, Shown e k o (lo r) ∧ ∀ t ∈ Set.Icc (lo r) (hi r), Ready j o t) ∨
    ∀ t ∈ Set.Icc (lo r) (hi r), ∀ o, ¬Shown e k o t

/-- Dates of the samples. -/
structure Calendar (e : j.Task) (lo hi : ℕ → Time) : Prop where
  span : ∀ r < 16, lo r ≤ hi r
  apart : ∀ r m, r < m → m < 16 → hi r+1002*arc j.s ≤ lo m
  soon : ∀ r < 16, ∀ t ∈ Set.Icc (lo r) (hi r), MailTime.soon g j e t

/-- A clean stretch, and samples on it which fail for side `k`. -/
structure Failed (e : j.Task) (k : Bool) (lo hi : ℕ → Time) (d T : Time) (P : Finset ℕ) : Prop where
  clear : ∀ o, Ten.nearSide j.s.next.B e.x k o → j.clearBand o d T
  on : ∀ r ∈ P, r < 16 ∧ d+1002*arc j.s ≤ lo r ∧ hi r ≤ T
  bad : ∀ r ∈ P, ¬Good e k lo hi r

theorem Failed.sub {P Q : Finset ℕ} (f : Failed e k lo hi d T P) (h : Q ⊆ P) : Failed e k lo hi d T Q :=
  ⟨f.clear,fun r on => f.on r (h on),fun r on => f.bad r (h on)⟩

/-- One colony loses at most two samples on one stretch. -/
theorem Failed.two {P : Finset ℕ} (f : Failed e k lo hi d T P) (init : j.startBirth) (cal : Calendar e lo hi)
    (same : ∀ r ∈ P, Shown e k o (lo r)) : P.card ≤ 2 := by
  by_contra! more
  obtain ⟨Q,sub,three⟩ := Finset.exists_subset_card_eq (show 3 ≤ P.card by omega)
  let q := Q.orderEmbOfFin three
  have on (i) : q i ∈ P := sub (Q.orderEmbOfFin_mem three i)
  have one : q 0 < q 1 := q.strictMono (by decide)
  have two : q 1 < q 2 := q.strictMono (by decide)
  obtain ⟨c,v,vl,lv,sup⟩ := (same _ (on 1)).support
  obtain ⟨o1,half,big,_⟩ := arc_sizes j
  have g1 := cal.apart _ _ one (f.on _ (on 1)).1
  have g2 := cal.apart _ _ two (f.on _ (on 2)).1
  have clear := f.clear o (same _ (on 0)).1
  have pair : ∀ t ∈ Set.Icc (lo (q 0)) (hi (q 0)), ∀ u ∈ Set.Icc (lo (q 2)) (hi (q 2)), Ready j o t ∨ Ready j o u := by
    intro t ht u hu
    have s1 := cal.soon _ (f.on _ (on 0)).1 t ht
    have s2 := cal.soon _ (f.on _ (on 2)).1 u hu
    have start := (f.on _ (on 0)).2.1
    have len := cal.span _ (f.on _ (on 1)).1
    refine first_or_last init clear ?_ ?_ ?_ (hu.2.trans (f.on _ (on 2)).2.2) ?_ sup
    · refine le_trans ?_ (start.trans ht.1)
      exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
    · have h := ht.2
      rify at g1 h lv big half o1 ⊢; linarith only [g1,h,lv,big,half,o1]
    · have h := hu.1
      rify at g2 h vl len big half o1 ⊢; linarith only [g2,h,vl,len,big,half,o1]
    have h1 := s1.1
    have h2 := s2.2
    rify at h1 h2 ⊢; linarith only [h1,h2,NNReal.coe_nonneg j.s.next.low]
  by_cases h : ∀ t ∈ Set.Icc (lo (q 0)) (hi (q 0)), Ready j o t
  · exact f.bad _ (on 0) (.inl ⟨o,same _ (on 0),h⟩)
  push Not at h
  obtain ⟨t,ht,no⟩ := h
  exact f.bad _ (on 2) (.inl ⟨o,same _ (on 2),fun u hu => (pair t ht u hu).resolve_left no⟩)

/-- Without a new letter up to their ends at most two samples fail. -/
theorem Failed.before {P : Finset ℕ} (f : Failed e k lo hi d T P) (init : j.startBirth)
    (wide : Twenty.guarded j.r j.h e.x e.a true) (cal : Calendar e lo hi)
    (none : ∀ r ∈ P, ∀ o s, Fresh e k o s → hi r < s) : P.card ≤ 2 := by
  rcases P.eq_empty_or_nonempty with rfl|some
  · simp
  have start (r) (on : r ∈ P) := cal.soon r (f.on r on).1 (lo r) ⟨le_rfl,cal.span r (f.on r on).1⟩
  have seen (r) (on : r ∈ P) : ∃ o, Shown e k o (lo r) := by
    by_contra! no
    refine f.bad r on (.inr fun t ht o h => ?_)
    obtain ⟨s,_,st,new⟩ := fresh_of init wide (start r on) (cal.soon r (f.on r on).1 t ht) ht.1 h (no o)
    exact (none r on o s new).not_ge (st.trans ht.2)
  let m := P.min' some
  have mP : m ∈ P := P.min'_mem some
  obtain ⟨o,h⟩ := seen m mP
  refine f.two init cal (o:=o) fun r on => ?_
  obtain ⟨p,hp⟩ := seen r on
  have mr : m ≤ r := P.min'_le r on
  have time : lo m ≤ lo r := by
    rcases mr.eq_or_lt with eq|lt
    · rw [eq]
    exact (cal.span m (f.on m mP).1).trans (le_self_add.trans (cal.apart m r lt (f.on r on).1))
  by_cases old : Shown e k p (lo m)
  · exact h.unique init (start m mP) old ▸ hp
  obtain ⟨s,_,st,new⟩ := fresh_of init wide (start m mP) (start r on) time hp old
  exact absurd (st.trans (cal.span r (f.on r on).1)) (none r on p s new).not_ge

/-- After a new letter at most two samples fail. -/
theorem Failed.after {P : Finset ℕ} (f : Failed e k lo hi d T P) (init : j.startBirth) (cal : Calendar e lo hi)
    (new : Fresh e k o s) (late : ∀ r ∈ P, s ≤ lo r) : P.card ≤ 2 :=
  f.two init cal fun r on => new.stay _ (late r on) (cal.soon r (f.on r on).1 (lo r) ⟨le_rfl,cal.span r (f.on r on).1⟩)

/-- **A third sample fails only where a new letter comes into sight.** -/
theorem Failed.three {P : Finset ℕ} (f : Failed e k lo hi d T P) (init : j.startBirth)
    (wide : Twenty.guarded j.r j.h e.x e.a true) (cal : Calendar e lo hi) :
    P.card ≤ 2 ∨ P.card ≤ 3 ∧ ∃ o s, Fresh e k o s ∧ ∃ r ∈ P, s ≤ hi r := by
  let Q := P.filter fun r => ∃ o s, Fresh e k o s ∧ s ≤ hi r
  let R := P.filter fun r => ¬∃ o s, Fresh e k o s ∧ s ≤ hi r
  have cut : Q.card+R.card = P.card := P.card_filter_add_card_filter_not _
  have first : R.card ≤ 2 := (f.sub (P.filter_subset _)).before init wide cal fun r on o s new => by
    by_contra! le
    exact (Finset.mem_filter.mp on).2 ⟨o,s,new,le⟩
  rcases Q.eq_empty_or_nonempty with none|some
  · left; rw [none,Finset.card_empty] at cut; omega
  let m := Q.min' some
  obtain ⟨mP,o,s,new,sm⟩ := Finset.mem_filter.mp (Q.min'_mem some)
  by_cases early : s ≤ d+arc j.s
  · left
    refine f.after init cal new fun r on => early.trans ((add_le_add_right ?_ _).trans (f.on r on).2.1)
    exact le_mul_of_one_le_left zero_le (by norm_num)
  right
  refine ⟨?_,o,s,new,m,mP,sm⟩
  have single : Q ⊆ {m} := by
    intro r on
    rw [Finset.mem_singleton]
    by_contra ne
    have mr : m < r := lt_of_le_of_ne (Q.min'_le r on) (Ne.symm ne)
    have rP := (Finset.mem_filter.mp on).1
    have gap := cal.apart m r mr (f.on r rP).1
    obtain ⟨o1,half,big,_⟩ := arc_sizes j
    have sl : s+1002*arc j.s ≤ lo r := (add_le_add_left sm _).trans gap
    have low : s ≤ lo r := le_self_add.trans sl
    have date := cal.soon r (f.on r rP).1
    refine f.bad r rP (.inl ⟨o,new.stay _ low (date _ ⟨le_rfl,cal.span r (f.on r rP).1⟩),fun t ht => ?_⟩)
    have h1 := ht.1
    have h2 := (date t ht).2
    have h3 := new.soon.1
    refine ready_after new.taken (dry_to (f.clear o new.shown.1) (ht.2.trans (f.on r rP).2.2)) ?_ ?_ ?_
    · push Not at early
      rify at early big half o1 ⊢; linarith only [early,big,half,o1]
    · rify at sl h1 big half o1 ⊢; linarith only [sl,h1,big,half,o1]
    rify at h2 h3 ⊢; linarith only [h2,h3,NNReal.coe_nonneg j.s.next.low]
  have := Finset.card_le_card single
  rw [Finset.card_singleton] at this
  omega

/-- **A side loses at most five samples on the two stretches before and after a strike.** -/
theorem side_loss {P Q : Finset ℕ} {d' T' : Time} (one : Failed e k lo hi d T P) (two : Failed e k lo hi d' T' Q)
    (order : ∀ r ∈ P, ∀ m ∈ Q, r < m) (init : j.startBirth) (wide : Twenty.guarded j.r j.h e.x e.a true)
    (cal : Calendar e lo hi) : P.card+Q.card ≤ 5 := by
  rcases one.three init wide cal with small|⟨three,o,s,new,r,rP,sr⟩
  · rcases two.three init wide cal with h|⟨h,_⟩ <;> omega
  have := two.after init cal new fun m on =>
    sr.trans (le_self_add.trans (cal.apart r m (order r rP m on) (two.on m on).1))
  omega

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.side_loss
