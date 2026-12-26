module

public import Race.Fall
public import Gacs.Paper.Time19.PressureStamp

/-! §21.9. What is left of a cut home shows what the home showed. A cell takes its stage, its size and its bit only
from the next cell of its home, and the bit only from one of its own age. A center born anew has a small age. So for the
time in which the old cells go, what they show is what the whole home showed, changed at most by their own calendar.
A foreign bit does not run through them. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)
variable {g : Goal} {e : Round g} {c : ℤ} {i k : Address e.j.s} {r : Bool} {a b t u v T : Time} {N D : ℕ}

/-- What a cell shows of its home. -/
@[ext] structure Face where
  age : ℕ
  start : ℕ
  stop : ℕ
  size : ℕ
  bit : Bool

def face (e : Round g) (c : ℤ) (i : Address e.j.s) (t : Time) : Face :=
  let x := (col e.j c i.val t).core.val
  ⟨x.age.val,x.stageStart.val,x.stageEnd.val,x.size.val,x.dominant⟩

/-- One call: the calendar goes on, the size may change at the count only, and the bit is kept, or tossed at the start of
a stage other than the first, or it is that of a cell of the home with the same age or one more. -/
structure Turns (R : ℕ) (G : Face → Prop) (f h : Face) : Prop where
  low : f.age ≤ h.age
  high : h.age ≤ f.age + 1
  keep : f.age ≠ f.stop → h.start = f.start ∧ h.stop = f.stop
  roll : f.age = f.stop → h.start = f.age ∧ h.stop = f.age + R*f.size
  size : h.age = f.age + 1 ∧ f.age + 2 = f.start + (f.stop-f.start)/10 ∨ h.size = f.size
  bit : h.bit = f.bit ∨ f.age = f.start ∧ f.age ≠ 0 ∨ ∃ x, G x ∧ f.age ≤ x.age ∧ x.age ≤ f.age+1 ∧ h.bit = x.bit

theorem turns (was : here e c i u) (step : Follows (atCol e.j c i.val u) (col e.j c i.val t)) (on : here e c i t) :
    Turns e.j.s.plan.R (fun x => ∃ k : Address e.j.s, dist e.j k ≤ dist e.j i ∧ here e c k u ∧ x = face e c k u)
      (face e c i u) (face e c i t) := by
  obtain ⟨_,s,f⟩ := captured step was.1 on.1
  obtain ⟨_,a,z,d⟩ := readout step was.1 on.1
  have age : ageAt e c i t = (ageOut (atCol e.j c i.val u)).val := congrArg Fin.val a
  refine ⟨(advances (i:=atCol e.j c i.val u) was.1).trans_eq age.symm,
    age.trans_le (advance (i:=atCol e.j c i.val u) was.1),fun no => ?_,fun yes => ?_,?_,?_⟩
  · have stage : stageUpdate (atCol e.j c i.val u).center.2.core.val = (atCol e.j c i.val u).center.2.core.val :=
      ite_eq_right fun q => no q.2
    rw [stage] at s f
    exact ⟨congrArg Fin.val s,congrArg Fin.val f⟩
  · have stage : rawStamp (stageUpdate (atCol e.j c i.val u).center.2.core.val) = _ :=
      (stampUpdate (x:=(atCol e.j c i.val u).center.2.core.val) was.1).symm.trans (ite_eq_left yes)
    exact ⟨(congrArg Fin.val s).trans (congrArg Stamp.start stage),(congrArg Fin.val f).trans (congrArg Stamp.limit stage)⟩
  · by_cases q : (atCol e.j c i.val u).center.2.sprout.kind = .germ ∧
        (ageOut (atCol e.j c i.val u)).val = (atCol e.j c i.val u).center.2.sprout.age.val+1 ∧
        (ageOut (atCol e.j c i.val u)).val + 1 = (atCol e.j c i.val u).center.2.sprout.stageStart.val +
          ((atCol e.j c i.val u).center.2.sprout.stageEnd.val-(atCol e.j c i.val u).center.2.sprout.stageStart.val)/10
    · left
      have one := q.2.1
      have two := q.2.2
      rw [one] at two
      exact ⟨age.trans one,two⟩
    · exact .inr (congrArg Fin.val (z.trans (ite_eq_right q)))
  · have new : (face e c i t).bit = dominantStep (atCol e.j c i.val u) := d
    generalize (face e c i t).bit = v at new ⊢
    subst new
    suffices ∀ v, dominantStep (atCol e.j c i.val u) = v → v = (face e c i u).bit ∨ (face e c i u).age = (face e c i u).start ∧ (face e c i u).age ≠ 0 ∨
      ∃ x, (∃ k : Address e.j.s, dist e.j k ≤ dist e.j i ∧ here e c k u ∧ x = face e c k u) ∧ (face e c i u).age ≤ x.age ∧
        x.age ≤ (face e c i u).age+1 ∧ v = x.bit from this _ rfl
    intro v new
    rw [dominantStep] at new
    dsimp only at new
    rw [ite_eq_right (not_not.mpr (show (atCol e.j c i.val u).center.2.sprout.kind = .germ from was.1))] at new
    by_cases off : (atCol e.j c i.val u).center.2.sprout.addr.val = center e.j.s
    · rw [ite_eq_left off] at new
      split at new
      · rename_i q
        exact .inr (.inl ⟨congrArg Fin.val q.1,q.2.2⟩)
      · exact .inl new.symm
    rw [ite_eq_right off] at new
    split at new
    · rename_i q
      right; right
      obtain ⟨k,pos,there,side⟩ := seenBeside was q.1
      have label : (atCol e.j c i.val u).center.2.sprout.addr.val = i.val := was.2
      refine ⟨face e c k u,⟨k,?_,there,rfl⟩,?_,?_,?_⟩
      · rw [label] at pos off
        have off : i.val ≠ center e.j.s := off
        unfold dist
        by_cases way : i.val < center e.j.s
        · have pos : k.val = i.val + 1 := pos.trans (by rw [decide_eq_true way]; rfl)
          omega
        · have pos : k.val = i.val + -1 := pos.trans (by rw [decide_eq_false way]; rfl)
          omega
      · have := q.2.1
        change (col e.j c i.val u).core.val.age.val ≤ (((atCol e.j c i.val u).side _).2.core.val.age.val) at this
        rw [side] at this
        exact this
      · have := q.2.2
        change (((atCol e.j c i.val u).side _).2.core.val.age.val) ≤ (col e.j c i.val u).core.val.age.val + 1 at this
        rw [side] at this
        exact this
      · exact new.symm.trans (congrArg (fun d : D e.j.s => d.core.val.dominant) side)
    · exact .inl new.symm

/-- §21.9. The remnant of a home. J m is a property of what is shown, for m calls after the window [a,T), kept by each
call. Cells with J are older than N, and the center stands up to a date w. Then up to b each cell up to a distance D has J,
or it comes from a center born after w. -/
theorem remnant (seed : Seeded) (home : housed e c) (cap : b ≤ e.stop) (span : a + 2*e.j.s.high ≤ T) (J : ℕ → Face → Prop)
    (base : ∀ t, a ≤ t → t < T → ∀ i, dist e.j i ≤ D → here e c i t → J 0 (face e c i t))
    (old : ∀ m x, J m x → N < x.age)
    (next : ∀ m x y, m < N → J m x → Turns e.j.s.plan.R (fun z => ∃ m ≤ N, J m z) x y → J (m+1) y)
    (fast : b < a + (↑(N+1):Time)*(e.j.s.low/4)) {w : Time} (aw : a ≤ w)
    (core : ∀ s, a ≤ s → s ≤ w → ∀ i, dist e.j i = 0 → here e c i s) :
    ∀ t ∈ Set.Icc a b, ∀ i, dist e.j i ≤ D → here e c i t →
      (∃ m : ℕ, m ≤ N ∧ a + (m:Time)*(e.j.s.low/4) ≤ t ∧ J m (face e c i t)) ∨
      ∃ m : ℕ, m ≤ N ∧ w + (m:Time)*(e.j.s.low/4) ≤ t ∧ ageAt e c i t ≤ m := by
  suffices ∀ n, ∀ t : Time, ⌊t⌋₊ = n → t ∈ Set.Icc a b → ∀ i, dist e.j i ≤ D → here e c i t →
      (∃ m : ℕ, m ≤ N ∧ a + (m:Time)*(e.j.s.low/4) ≤ t ∧ J m (face e c i t)) ∨
      ∃ m : ℕ, m ≤ N ∧ w + (m:Time)*(e.j.s.low/4) ≤ t ∧ ageAt e c i t ≤ m from fun t ht => this _ t rfl ht
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t date ht i inn on
    by_cases early : t < T
    · exact .inl ⟨0,Nat.zero_le _,by simpa using ht.1,base t ht.1 early i inn on⟩
    have capT := ht.2.trans cap
    obtain ⟨u,v,less,lag,vt,up,_,_,step,soon⟩ := lastCall (seed g e.j) (home i).inside capT on.1
    change Follows (atCol e.j c i.val u) (col e.j c i.val t) at step
    have ut : u ≤ t := (le_self_add.trans lag).trans vt
    have au : a ≤ u := by
      refine le_of_add_le_add_right (span.trans ((not_lt.mp early).trans
        ((soon.trans (add_le_add_left up.le _)).trans_eq ?_)))
      ring
    have before (k) (l : dist e.j k ≤ D) (h : here e c k u) :=
      ih _ (date ▸ less.trans_le (Nat.floor_mono vt)) u rfl ⟨au,ut.trans ht.2⟩ k l h
    have small {m : ℕ} {s : Time} (h : a + (m:Time)*(e.j.s.low/4) ≤ s) (sb : s ≤ b) : m ≤ N := by
      have : (m:Time)*(e.j.s.low/4) < (↑(N+1):Time)*(e.j.s.low/4) :=
        lt_of_add_lt_add_left ((h.trans sb).trans_lt fast)
      have := lt_of_mul_lt_mul_right this zero_le
      exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp this)
    have more {a : Time} {m : ℕ} (h : a + (m:Time)*(e.j.s.low/4) ≤ u) : a + (↑(m+1):Time)*(e.j.s.low/4) ≤ t := by
      refine le_trans (le_of_eq ?_) ((add_le_add_left h (e.j.s.low/4)).trans (lag.trans vt))
      push_cast; ring
    by_cases was : (col e.j c i.val u).kind = .germ
    · have prev : here e c i u := ⟨was,(congrArg Subtype.val (captured step was on.1).1).symm.trans on.2⟩
      have act := turns prev step on
      rcases before i inn prev with ⟨m,_,hm,p⟩|⟨m,_,hm,young⟩
      · refine .inl ⟨m+1,small (more hm) ht.2,more hm,(next m _ _ (small (more hm) ht.2) p
          {act with bit := ?_})⟩
        rcases act.bit with same|toss|⟨x,⟨k,near',there,eq⟩,lo,hi,same⟩
        · exact .inl same
        · exact .inr (.inl toss)
        rcases before k (near'.trans inn) there with ⟨m',mN',_,p'⟩|⟨m',mN',_,young⟩
        · exact .inr (.inr ⟨x,⟨m',mN',eq ▸ p'⟩,lo,hi,same⟩)
        · have := old _ _ p
          have : x.age ≤ m' := by rw [eq]; exact young
          omega
      · have : ageAt e c i t ≤ ageAt e c i u + 1 := act.high
        exact .inr ⟨m+1,small ((add_le_add_left aw _).trans (more hm)) ht.2,more hm,by omega⟩
    · rcases madeFull seed home.roomy capT on ut step was with ⟨mid,zero⟩|⟨k,q,inw,there,_,age,s,f,z,d⟩
      · have late : w ≤ u := by
          by_contra! early
          refine was (core u au early.le i ?_).1
          unfold dist; omega
        exact .inr ⟨0,Nat.zero_le _,by simpa using late.trans ut,zero.le⟩
      have same : face e c i t = face e c k u :=
        Face.ext (congrArg Fin.val age) (congrArg Fin.val s) (congrArg Fin.val f) (congrArg Fin.val z) d
      rcases before k ((Nat.le_succ _).trans (inw.2.le.trans inn)) there with ⟨m,mN,hm,p⟩|⟨m,mN,hm,young⟩
      · exact .inl ⟨m,mN,hm.trans ut,same ▸ p⟩
      · exact .inr ⟨m,mN,hm.trans ut,(congrArg Face.age same).trans_le young⟩

/-- Inside a stage the stage and the bit are kept, whatever is counted. -/
def InStage (σ τ : ℕ) (β : Bool) (N A B m : ℕ) (x : Face) : Prop :=
  x.start = σ ∧ x.stop = τ ∧ x.bit = β ∧ A ≤ x.age ∧ x.age ≤ B + m ∧ m ≤ N

theorem InStage.next {R σ τ A B N m : ℕ} {β : Bool} {x y : Face} (opened : σ < A) (closed : B+N < τ) (lt : m < N)
    (p : InStage σ τ β N A B m x) (h : Turns R (fun z => ∃ m ≤ N, InStage σ τ β N A B m z) x y) :
    InStage σ τ β N A B (m+1) y := by
  obtain ⟨s,f,d,lo,hi,_⟩ := p
  obtain ⟨s',f'⟩ := h.keep (by omega)
  have := h.low
  have := h.high
  refine ⟨s'.trans s,f'.trans f,?_,by omega,by omega,lt⟩
  rcases h.bit with same|toss|⟨z,⟨_,_,q⟩,_,_,same⟩
  · exact same.trans d
  · omega
  · exact same.trans q.2.2.1

/-- Past the count the size is kept too. -/
def Counted (σ τ w : ℕ) (β : Bool) (N A B m : ℕ) (x : Face) : Prop := InStage σ τ β N A B m x ∧ x.size = w

theorem Counted.next {R σ τ w A B N m : ℕ} {β : Bool} {x y : Face} (opened : σ < A) (closed : B+N < τ)
    (past : σ+(τ-σ)/10 ≤ A+1) (lt : m < N) (p : Counted σ τ w β N A B m x)
    (h : Turns R (fun z => ∃ m ≤ N, Counted σ τ w β N A B m z) x y) : Counted σ τ w β N A B (m+1) y := by
  refine ⟨InStage.next opened closed lt p.1 {h with bit := ?_},?_⟩
  · rcases h.bit with same|toss|⟨z,⟨n,hn,q⟩,l,k,same⟩
    · exact .inl same
    · exact .inr (.inl toss)
    · exact .inr (.inr ⟨z,⟨n,hn,q.1⟩,l,k,same⟩)
  · obtain ⟨⟨s,f,_,lo,_,_⟩,z⟩ := p
    rcases h.size with due|same
    · rw [s,f] at due; omega
    · exact same.trans z

/-- Near the turn of a stage: the size is kept, and each cell is at the end of its stage or at the beginning. -/
def Turning (w N K m : ℕ) (x : Face) : Prop :=
  x.size = w ∧ N < x.age ∧ x.start ≤ x.age ∧ x.age ≤ x.stop ∧
    (10*(K+N+3) < x.stop-x.start ∧ (x.stop ≤ x.age + K ∨ x.age ≤ x.start + K + m) ∨ x.age = x.stop)

theorem Turning.next {R w N K m : ℕ} {G : Face → Prop} {x y : Face} (lt : m < N) (wide : 10*(K+N+3) < R*w)
    (p : Turning w N K m x) (h : Turns R G x y) : Turning w N K (m+1) y := by
  obtain ⟨z,old,lo,up,side⟩ := p
  have := h.low
  have := h.high
  have size : y.size = w := by
    rcases h.size with due|same
    · omega
    · exact same.trans z
  by_cases eq : x.age = x.stop
  · obtain ⟨s,f⟩ := h.roll eq
    rw [z] at f
    exact ⟨size,by omega,by omega,by omega,.inl ⟨by omega,.inr (by omega)⟩⟩
  · obtain ⟨s,f⟩ := h.keep eq
    exact ⟨size,by omega,by omega,by omega,.inl ⟨by omega,by omega⟩⟩

/-- Inside a stage of length R v which begins at σ: a cell shows the size v of the stage until its count. -/
def Staged (σ τ v : ℕ) (β : Bool) (N A B m : ℕ) (x : Face) : Prop :=
  InStage σ τ β N A B m x ∧ (x.size = v ∨ σ+(τ-σ)/10 ≤ x.age+1)

theorem Staged.next {R σ τ v A B N m : ℕ} {β : Bool} {x y : Face} (opened : σ < A) (closed : B+N < τ) (lt : m < N)
    (p : Staged σ τ v β N A B m x) (h : Turns R (fun z => ∃ m ≤ N, Staged σ τ v β N A B m z) x y) :
    Staged σ τ v β N A B (m+1) y := by
  have low := h.low
  have high := h.high
  refine ⟨InStage.next opened closed lt p.1 {h with bit := ?_},?_⟩
  · rcases h.bit with same|toss|⟨z,⟨n,hn,q⟩,l,k,same⟩
    · exact .inl same
    · exact .inr (.inl toss)
    · exact .inr (.inr ⟨z,⟨n,hn,q.1⟩,l,k,same⟩)
  · obtain ⟨⟨s,f,_,lo,_,_⟩,z⟩ := p
    rcases h.size with due|same
    · rw [s,f] at due; right; omega
    · rcases z with z|z
      · exact .inl (same.trans z)
      · right; omega

end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.remnant
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Counted.next
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Turning.next
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Staged.next
