module

public import Ports.Filled
public import Calm24
public import Sided24
public import Apart24
public import Unsound24

/-! commonLatch on the joint tree, 24 Dec. **Some group is good, for a clear task.** Clear twin of
`Ports.Groups` (`Plan.once`, `Plan.good`; CLAUDE_1's proofs where unchanged). No strike on the home
body; instead one island date per side. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
open Cradle.Glass
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val}
variable {e : j.Task} {q : Six.Schedule (completed e).window} {b c i m n : ℕ} {d s t v₀ : Time} {k : Bool} {h : Fin 6}
variable {P T : ℕ → Time} {L H : ℕ → ℕ → Time}


variable {vk : Time} {v : Bool → Time} {o : ℤ}

/-- The two side dates together: away from both, nothing in the padded window is damaged. -/
theorem clean_sides (a : Clear24.SideClean e false (v false)) (b : Clear24.SideClean e true (v true)) :
    Clear24.Clean e (v false) (v true) := by
  intro x hx t lo hi o0 o1
  rcases lt_or_ge x e.x with h|h
  · exact a x hx (by simpa using h) t lo hi o0
  exact b x hx (by simpa using h) t lo hi o1

/-- Group `b` lies off the window of date `vv`. -/
def OffDate (j : Stage (Assembly.receiver.design g) g.val) (P T : ℕ → Time) (vv : Time) (b : ℕ) : Prop :=
  T b < vv-20*j.s.high ∨ vv-20*j.s.high+(1002*Thrust.arc j.s+40*j.s.high) < P b

theorem OffDate.split {vv : Time} (o : OffDate j P T vv b) :
    T b+20*j.s.high < vv ∨ vv+20*j.s.high+1002*Thrust.arc j.s < P b := by
  have sv : vv ≤ vv-20*j.s.high+20*j.s.high := le_tsub_add
  unfold OffDate at o
  rcases o with h|h
  · exact .inl (lt_tsub_iff_right.mp h)
  right
  generalize vv-20*j.s.high = s' at h sv
  rify at h sv ⊢; linarith only [h,sv]

theorem OffDate.out {vv : Time} (o : OffDate j P T vv b) (ht : t ∈ Set.Icc (P b) (T b)) :
    t+20*j.s.high ≤ vv ∨ vv+20*j.s.high+1002*Thrust.arc j.s ≤ t := by
  rcases o.split with h|h
  · exact .inl ((add_le_add_left ht.2 _).trans h.le)
  exact .inr (h.le.trans ht.1)

/-- A colony with a cell that passes the gate, in a group off both dates, is a full body from the home. -/
theorem Plan.far_ready (p : Plan e q P T L H) (init : j.startBirth) (wide : Twenty.guarded j.r j.h e.x e.a true)
    (clean : Clear24.Clean e (v false) (v true)) (on : b < 32) (off : ∀ k, OffDate j P T (v k) b)
    (ht : t ∈ Set.Icc (P b) (T b)) (side : Ten.nearSide j.s.next.B e.x k o) (cell : Thrust.Speaks j o t) :
    (j.s.next.B:ℤ) ≤ |o-e.x| := by
  have soon : MailTime.soon g j e t := ⟨(p.pre b on).lo.trans_le ht.1,ht.2.trans (p.soon on init wide).2⟩
  exact Thrust.far_speaker clean init soon ((p.far on).le.trans ht.1) ((off false).out ht) ((off true).out ht) side cell

/-- **One recheck of one side meets at most one group of a stretch off that side's date**, for a clear task. -/
theorem Plan.once_side (p : Plan e q P T L H) (init : j.startBirth) (wide : Twenty.guarded j.r j.h e.x e.a true)
    (cold : e.clearWork) (sc : Clear24.SideClean e k vk) (bc : b < c) (hc : c < 32) (ed : e.u ≤ d)
    (dP : d+100000000*j.s.high ≤ P b) (off : T c+20*j.s.high ≤ vk ∨ vk+20*j.s.high ≤ d)
    (home : ∀ o, Ten.nearSide j.s.next.B e.x k o → Thrust.Ready j o (P b) → (j.s.next.B:ℤ) ≤ |o-e.x|) (one : Rechecked e P T L k h b) (two : Rechecked e P T L k h c) : False := by
  obtain ⟨o,no,ro,i,oni,t,ht,ho⟩ := one
  obtain ⟨p',np,rp,l,onl,u,hu,hp⟩ := two
  have b32 : b < 32 := by omega
  obtain ⟨x1,x2,x3⟩ := p.order b32
  obtain ⟨y1,y2,y3⟩ := p.order hc
  have soon := p.soon hc init wide
  have far := p.apart bc hc
  have row := (q.above.calm (le_trans (by decide) (Assembly.receiver.room g)) (p.pre c hc).lo.le (p.post c hc).hi.le
    (Clear24.no_risk cold _ _)).2 u ⟨y1.trans hu.1,hu.2⟩
  refine Thrust.turn_once (a:=P b) (b:=T b) (T:=T c) (x:=e.x) (side:=k) (d:=d) no np
    (sc.band cold no (home o no (ro (P b) ⟨le_rfl,x3⟩)) ed (Thrust.soon_open init soon).2.le off)
    ((add_le_add_right (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (show (1:Time) ≤ 100000000 by norm_num) (zero_le (a:=j.s.high))) _).trans dP)
    ((p.settle b32).trans ht.1) ht.2 ?_ hu.2 ?_ ro (rp u ⟨y1.trans hu.1,hu.2⟩) row.cohort oni onl ho hp
  · have h1 := ht.2
    have h2 := y1.trans hu.1
    rify at far h1 h2 ⊢
    linarith only [far,h1,h2,NNReal.coe_nonneg (Thrust.arc j.s),NNReal.coe_nonneg j.s.high]
  have h1 := hu.2.trans soon.2
  have h2 : e.u ≤ P b := (p.pre b b32).lo.le
  rify at h1 h2 ⊢
  linarith only [h1,h2]

/-- The first group of a half. -/
def half (hh : Bool) : ℕ := if hh then 16 else 0

theorem half_le (hh : Bool) : half hh+16 ≤ 32 := by cases hh <;> decide

theorem pick_free {A B C D : Finset ℕ} (a : A.card ≤ 5) (b : B.card ≤ 2) (c : C.card ≤ 8) (d : D.card ≤ 16) :
    ∃ m < 32, m ∉ A ∧ m ∉ B ∧ m ∉ C ∧ m ∉ D := by
  by_contra! all
  have sub : Finset.range 32 ⊆ (A ∪ B) ∪ (C ∪ D) := by
    intro m hm
    have hm := Finset.mem_range.mp hm
    by_contra no
    simp only [Finset.mem_union,not_or] at no
    exact no.2.2 (all m hm no.1.1 no.1.2 no.2.1)
  have h := Finset.card_le_card sub
  rw [Finset.card_range] at h
  have h1 := Finset.card_union_le (A ∪ B) (C ∪ D)
  have h2 := Finset.card_union_le A B
  have h3 := Finset.card_union_le C D
  omega

/-- **Some group is good, for a clear task.** Two islands may stand in the padded window, one on each side of the
home body, each near one date. Among the 32 groups: five may be lost; each date's window meets one; on each side,
before and after that side's date, each util lane is rechecked in at most one group and at most two groups of
either half are unsound. That is 5+2+8+16 = 31. -/
theorem Plan.good_clear (p : Plan e q P T L H) (init : j.startBirth) (wide : Twenty.guarded j.r j.h e.x e.a true)
    (cold : e.clearWork) (sc : ∀ k, Clear24.SideClean e k (v k)) (cap : captures j.r j.h e.x e.u)
    (lost : Finset ℕ) (few : lost.card ≤ 5) :
    ∃ b < 32, b ∉ lost ∧ (∀ k, Thrust.Sound e k P T b) ∧ (∀ k, OffDate j P T (v k) b) ∧
      (∀ x, around e x → ∀ t ∈ Set.Icc (P b) (T b), guard j.M j.h x t true) ∧
      ∀ k h, Legal.bank h = Slot.util → ¬Rechecked e P T L k h b := by
  obtain ⟨one,half',big,_⟩ := Thrust.arc_sizes j
  have pos : 0 < (j.s.high:ℝ) := NNReal.coe_pos.mpr (j.M.P.pos.trans_le j.M.P.ordered)
  have clean := clean_sides (sc false) (sc true)
  have late := Thrust.capture_late cap
  change 100000000000*j.s.high ≤ e.u at late
  have start (k : Bool) : v k-20*j.s.high+20*j.s.high ≤ v k ∨ v k+20*j.s.high ≤ e.u := by
    rcases le_total (20*j.s.high) (v k) with h|h
    · exact .inl (tsub_add_cancel_of_le h).le
    right
    rify at h late one ⊢; linarith only [h,late,one]
  -- the rechecks
  let F (w : Bool × Bool × Bool) : Finset ℕ := (Finset.range 32).filter fun b =>
    (∀ k, OffDate j P T (v k) b) ∧
    (if w.1 then T b+20*j.s.high < v w.2.1 else v w.2.1+20*j.s.high+1002*Thrust.arc j.s < P b) ∧
      Rechecked e P T L w.2.1 (if w.2.2 then 4 else 5) b
  have single (w) : (F w).card ≤ 1 := by
    rw [Finset.card_le_one_iff]
    have no (b c') (hb : b ∈ F w) (hc : c' ∈ F w) (lt : b < c') : False := by
      obtain ⟨b32,ob,wb,rb⟩ := Finset.mem_filter.mp hb
      obtain ⟨c32,_,wc,rc⟩ := Finset.mem_filter.mp hc
      have b32 := Finset.mem_range.mp b32
      have c32 := Finset.mem_range.mp c32
      have home : ∀ o, Ten.nearSide j.s.next.B e.x w.2.1 o → Thrust.Ready j o (P b) → (j.s.next.B:ℤ) ≤ |o-e.x| :=
        fun o no rdy => p.far_ready init wide clean b32 ob ⟨le_rfl,(p.order b32).2.2⟩ no rdy.cell
      by_cases side : w.1 = true
      · rw [ite_eq_left side] at wb wc
        exact p.once_side init wide cold (sc w.2.1) lt c32 le_rfl
          ((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans (p.warm b32))
          (.inl wc.le) home rb rc
      rw [ite_eq_right side] at wb wc
      refine p.once_side init wide cold (sc w.2.1) lt c32 (d:=max e.u (v w.2.1+20*j.s.high)) (le_max_left _ _) ?_
        (.inr (le_max_right _ _)) home rb rc
      rcases le_total e.u (v w.2.1+20*j.s.high) with le|le
      · rw [max_eq_right le]
        rify at wb half' big ⊢; linarith only [wb,half',big,pos]
      rw [max_eq_left le]
      exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans (p.warm b32)
    intro b c' hb hc
    rcases lt_trichotomy b c' with lt|eq|lt
    · exact (no b c' hb hc lt).elim
    · exact eq
    exact (no c' b hc hb lt).elim
  have h5 : (Finset.univ.biUnion F).card ≤ 8 := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun w _ => single w).trans ?_)
    simp
  -- the unsound groups of each half
  let U (w : Bool × Bool × Bool) : Finset ℕ := (Finset.range 16).filter fun r =>
    (∀ k, OffDate j P T (v k) (half w.1+r)) ∧
    (if w.2.2 then T (half w.1+r)+20*j.s.high < v w.2.1
      else v w.2.1+20*j.s.high+1002*Thrust.arc j.s < P (half w.1+r)) ∧
      ¬Thrust.Sound e w.2.1 P T (half w.1+r)
  have few2 (w : Bool × Bool × Bool) : (U w).card ≤ 2 := by
    obtain ⟨cal,_,_⟩ := p.calendar (half_le w.1) init wide
    have in32 (r) (on : r < 16) : half w.1+r < 32 := by have := half_le w.1; omega
    have life (r) (on : r < 16) : T (half w.1+r) ≤ e.v :=
      (Thrust.soon_open init (p.soon (in32 r on) init wide)).2.le
    by_cases side : w.2.2 = true
    · refine Thrust.two_unsound_side (k:=w.2.1) (d:=e.u) (T:=min (v w.2.1-20*j.s.high) e.v) init wide clean
        (sc w.2.1) cold cal le_rfl (min_le_right _ _)
        ((start w.2.1).imp_left ((add_le_add_left (min_le_left _ _) _).trans)) ?_ ?_ ?_
      · intro r on
        obtain ⟨r16,_,st,_⟩ := Finset.mem_filter.mp on
        have r16 := Finset.mem_range.mp r16
        rw [ite_eq_left side] at st
        exact ⟨r16,(p.far (in32 r r16)).le,le_min (lt_tsub_iff_right.mpr st).le (life r r16)⟩
      · intro r on t ht
        obtain ⟨_,off,_,_⟩ := Finset.mem_filter.mp on
        exact ⟨(off false).out ht,(off true).out ht⟩
      exact fun r on => (Finset.mem_filter.mp on).2.2.2
    refine Thrust.two_unsound_side (k:=w.2.1) (d:=max e.u (v w.2.1+20*j.s.high)) (T:=e.v) init wide clean
      (sc w.2.1) cold cal (le_max_left _ _) le_rfl (.inr (le_max_right _ _)) ?_ ?_ ?_
    · intro r on
      obtain ⟨r16,_,st,_⟩ := Finset.mem_filter.mp on
      have r16 := Finset.mem_range.mp r16
      rw [ite_eq_right side] at st
      refine ⟨r16,?_,life r r16⟩
      rcases le_total e.u (v w.2.1+20*j.s.high) with h|h
      · rw [max_eq_right h]; exact st.le
      rw [max_eq_left h]; exact (p.far (in32 r r16)).le
    · intro r on t ht
      obtain ⟨_,off,_,_⟩ := Finset.mem_filter.mp on
      exact ⟨(off false).out ht,(off true).out ht⟩
    exact fun r on => (Finset.mem_filter.mp on).2.2.2
  have h6 : (Finset.univ.biUnion fun w : Bool × Bool × Bool => (U w).image (half w.1+·)).card ≤ 16 := by
    refine Finset.card_biUnion_le.trans
      ((Finset.sum_le_sum fun w _ => Finset.card_image_le.trans (few2 w)).trans ?_)
    simp
  -- the one group each date's window may meet
  obtain ⟨z,hz⟩ : ∃ z : Bool → ℕ, ∀ k, ∀ r < 32, r ≠ z k → OffDate j P T (v k) r := by
    have h (k : Bool) := one_lost (n:=32) (lo:=P) (hi:=T) (s:=v k-20*j.s.high)
      (c:=1002*Thrust.arc j.s+40*j.s.high) (fun r on => (p.order on).2.2)
      (fun r on => p.apart (Nat.lt_succ_self r) on)
    exact ⟨fun k => (h k).choose,fun k => (h k).choose_spec⟩
  obtain ⟨b,on,kept,nz,nF,nU⟩ := pick_free few (Finset.card_le_two (a:=z false) (b:=z true)) h5 h6
  have off (k : Bool) : OffDate j P T (v k) b := by
    refine hz k b on fun eq => nz ?_
    cases k <;> simp [eq]
  refine ⟨b,on,kept,fun k => ?_,off,fun x hx t ht => ?_,fun k h eq bad => ?_⟩
  · by_contra bad
    obtain ⟨hh,r,r16,eqb⟩ : ∃ hh r, r < 16 ∧ half hh+r = b := by
      rcases Nat.lt_or_ge b 16 with h|h
      · exact ⟨false,b,h,by simp [half]⟩
      exact ⟨true,b-16,by omega,by simp only [half,ite_true]; omega⟩
    subst eqb
    rcases (off k).split with a|a
    · exact nU (Finset.mem_biUnion.mpr ⟨(hh,k,true),Finset.mem_univ _,Finset.mem_image.mpr
        ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr r16,off,a,bad⟩,rfl⟩⟩)
    exact nU (Finset.mem_biUnion.mpr ⟨(hh,k,false),Finset.mem_univ _,Finset.mem_image.mpr
      ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr r16,off,a,bad⟩,rfl⟩⟩)
  · have date : t ∈ Set.Icc e.u e.v :=
      ⟨(p.pre b on).lo.le.trans ht.1,ht.2.trans (Thrust.soon_open init (p.soon on init wide)).2.le⟩
    exact clean.tested hx date ⟨((off false).out ht).imp_right fun h => le_self_add.trans h,
      ((off true).out ht).imp_right fun h => le_self_add.trans h⟩
  have mem (w : Bool × Bool × Bool)
      (st : if w.1 then T b+20*j.s.high < v w.2.1 else v w.2.1+20*j.s.high+1002*Thrust.arc j.s < P b)
      (re : Rechecked e P T L w.2.1 (if w.2.2 then 4 else 5) b) : False :=
    nF (Finset.mem_biUnion.mpr ⟨w,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr on,off,st,re⟩⟩)
  rcases util_banks h eq with rfl|rfl <;> rcases (off k).split with a|a
  · exact mem (true,k,true) a bad
  · exact mem (false,k,true) a bad
  · exact mem (true,k,false) a bad
  exact mem (false,k,false) a bad

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Plan.once_side
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Plan.good_clear
