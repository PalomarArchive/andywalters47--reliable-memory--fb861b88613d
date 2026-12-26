module

public import Ports.Filled
public import Filled24

/-! commonLatch on the joint tree, 24 Dec. **An accepted group is kept, at one common date.**
CLAUDE_1's `Rule.decides` already closes every living column at the same date `T` (the date of the vote); its
statement hides the date. Here the same proof with the date kept, and the height of the column at that date
(three row lengths under Compute). The joint tree's `Post.Gate` needs one date for the whole row. -/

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
section
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val}
variable {e : j.Task} {q : Six.Schedule (completed e).window} {b i k m : ℕ} {lo hi : ℕ → Time} {T t : Time}

/-- The latches of all columns that live through are closed at the one date `T`, young, and hold this sample. -/
def KeptAt (z : Deposit.Take) (e : j.Task) (q : Six.Schedule (completed e).window) (T : Time) : Prop :=
  ∀ i, Duet.Any.Column (completed e).window q i → Duet.Any.Closed (completed e).window q i T ∧
    heightAt j (completed e).window.y i T+3*j.s.Q < j.s.compute ∧ ∀ k,
    (∀ lane, Post.digit j e.x i T k lane = z.digit i k lane) ∧ ((Post.memory j e.x i T).latch.port k).adj = z.tag i k

theorem KeptAt.kept {z : Deposit.Take} (h : KeptAt z e q T) : z.kept e q :=
  fun i c => ⟨T,(h i c).1,(h i c).2.2⟩

/-- **The decision of one group, with its date.** -/
theorem Rule.decides_at (R : Rule j) (on : b < 32) (cap : captures j.r j.h e.x e.u) (row : members j.r j.h e.x e.u)
    (s : Slots e q b lo hi) (early : (completed e).window.u+1000000000*j.s.high ≤ lo 0)
    (end' : Gate (completed e).window q.pivot q.summit (closing j.s b) T) (start : AllOpen e q (hi 0)) :
    AllOpen e q T ∨ ∀ m < 16, KeptAt (reading e hi m) e q T := by
  have room : 400000000 ≤ j.s.plan.R := le_trans (by decide) (Assembly.receiver.room g)
  obtain ⟨sp,big,bl,comp,_,_⟩ := slot_sizes j
  have step : 100000*j.s.Q ≤ FiveEcho.spacing j.s := by omega
  have z := q.above
  have order (m) (hm : m < 16) : lo m ≤ hi m := ((s m hm).1.ordered (s m hm).2 (by omega)).le
  have loT : ∀ m < 16, hi m < T := fun m hm => (s m hm).2.ordered end' (by
    unfold slotAge closing
    have := Nat.mul_le_mul_right (FiveEcho.spacing j.s) (show 16*b+m+1 ≤ 16*b+16 by omega)
    omega)
  obtain ⟨a,warm,al,_,small⟩ := opening_date z room (early.trans ((order 0 (by omega)).trans ((loT 0 (by omega)).le.trans end'.hi.le)))
  have wide := roomy j
  have aT : a ≤ T := al.trans (early.trans ((order 0 (by omega)).trans (loT 0 (by omega)).le))
  obtain ⟨S⟩ := z.site room cap wide (fun x => Caller.bank (Ribbon.receiver305 g).frame j.n x) aT end'.hi warm
  have pin : j.pinTime (completed e).window.u Twelve.reach ≤ a := by
    rw [j.pin_cost]
    exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans warm
  have low : 16*(FiveEcho.spacing j.s) ≤ (16*b+16)*FiveEcho.spacing j.s := Nat.mul_le_mul_right _ (Nat.le_add_left 16 (16*b))
  have top : (16*b+17)*FiveEcho.spacing j.s ≤ 513*FiveEcho.spacing j.s := Nat.mul_le_mul_right _ (by omega)
  have s16 : (16*b+17)*FiveEcho.spacing j.s = (16*b+16)*FiveEcho.spacing j.s+FiveEcho.spacing j.s := Nat.succ_mul _ _
  have zeroAt : FiveEcho.zero j.s.Q (FiveEcho.spacing j.s) (b+1) = (16*b+16)*FiveEcho.spacing j.s+(4096*j.s.Q+j.s.Q) := by
    unfold FiveEcho.zero; ring
  have gate7 : Verdict.gate j.s.Q (FiveEcho.zero j.s.Q (FiveEcho.spacing j.s) (b+1)) 7 =
      (16*b+16)*FiveEcho.spacing j.s+(4096*j.s.Q+j.s.Q)+84*j.s.Q := by
    rw [zeroAt]; unfold Verdict.gate; ring
  have law : S.Law (R.sight (completed e).window) (FiveEcho.zero j.s.Q (FiveEcho.spacing j.s) (b+1)) := by
    intro k u v c l h
    obtain ⟨view,tap,raw,old,side,new⟩ := R.at_call S room row end'.hi warm c (by omega)
    have key := FiveEcho.obeys (q:=j.s.Q) (step:=FiveEcho.spacing j.s) (b:=b+1) (i:=k) view tap raw (by omega) (by omega)
      ⟨by omega,by omega⟩ l h
    rw [old,← new] at key
    exact ⟨key.mark,fun d n seven lo hi => by rw [key.wave d n seven lo hi,side],key.keep,key.echo,key.shut⟩
  obtain ⟨no,verdict,veto⟩ := z.judged room cap wide S aT end'.hi warm (fun k hk => by
    have := small k hk
    change heightAt j e.x k a < _
    have := zeroAt
    omega) (R.honest (completed e).window) law
  have follows (i) (c : Duet.Any.Column (completed e).window q i) : FiveEcho.Follows j.s.Q (FiveEcho.spacing j.s) i
      ((16*b+17)*FiveEcho.spacing j.s) (heightAt j (completed e).window.y i)
      (fun t => Caller.bank (Ribbon.receiver305 g).frame j.n (j.h (point j (completed e).window.y i) t)) (S.call i) := by
    intro u v c h
    obtain ⟨view,tap,raw,old,_,new⟩ := R.at_call S room row end'.hi warm c (by omega)
    exact ⟨view,tap,raw,old,new⟩
  have strand (i) (c : Duet.Any.Column (completed e).window q i) := S.own pin end'.hi c.on c.run
  have inside (m) (hm : m < 16) : hi m ∈ Set.Icc a T :=
    ⟨al.trans (early.trans (by
      have : lo 0 ≤ hi m := by
        rcases Nat.eq_zero_or_pos m with rfl|p
        · exact order 0 (by omega)
        refine ((s 0 (by omega)).1.ordered (s m hm).2 ?_).le
        have : slotAge j.s b 0 ≤ slotAge j.s b m := Nat.mul_le_mul_right _ (by omega)
        omega
      exact this)),(loT m hm).le⟩
  have ages (i) (c : Duet.Any.Column (completed e).window q i) (m) (hm : m < 16) :=
    (s m hm).2.near z room (by omega) (warm.trans (inside m hm).1) c.on c.run
  have ageT (i) (c : Duet.Any.Column (completed e).window q i) := end'.near z room (by omega) (warm.trans aT) c.on c.run
  have slot (m : ℕ) : slotAge j.s b m = (16*b+m+1)*FiveEcho.spacing j.s := rfl
  have next (m : ℕ) : (16*b+m+2)*FiveEcho.spacing j.s = (16*b+m+1)*FiveEcho.spacing j.s+FiveEcho.spacing j.s := Nat.succ_mul _ _
  have cl : closing j.s b = (16*b+16)*FiveEcho.spacing j.s+(4096*j.s.Q+j.s.Q)+88*j.s.Q := rfl
  have away {n : ℕ} (l : (16*b+1)*FiveEcho.spacing j.s ≤ n) (h : n < (16*b+17)*FiveEcho.spacing j.s) :
      16*b+1 ≤ n/FiveEcho.spacing j.s ∧ n/FiveEcho.spacing j.s < 16*b+17 ∧
        n = (n/FiveEcho.spacing j.s)*FiveEcho.spacing j.s+n%FiveEcho.spacing j.s :=
    ⟨(Nat.le_div_iff_mul_le (by omega)).mpr l,(Nat.div_lt_iff_lt_mul (by omega)).mpr h,(Nat.div_add_mod' _ _).symm⟩
  have first1 : FiveEcho.spacing j.s ≤ (16*b+1)*FiveEcho.spacing j.s := Nat.le_mul_of_pos_left _ (by omega)
  have low1 : (16*b+1)*FiveEcho.spacing j.s ≤ (16*b+16)*FiveEcho.spacing j.s := Nat.mul_le_mul_right _ (by omega)
  have inU {i : ℕ} {u : Time} (on : i < j.s.Q) (l : (16*b+1)*FiveEcho.spacing j.s ≤ heightAt j (completed e).window.y i u)
      (hu : u ∈ Set.Icc a T ∨ ∀ r ∈ Set.Icc a T, heightAt j (completed e).window.y i u ≤ heightAt j (completed e).window.y i r) : u ∈ Set.Icc a T :=
    hu.resolve_right fun early => by
      have x := early a ⟨le_rfl,aT⟩
      have y := small i on
      change heightAt j (completed e).window.y i a ≤ _ at y
      omega
  by_cases yes : no
  · -- the row stays open
    left
    intro i c
    have R' := strand i c
    have P := R'.induct (fun n x => (16*b+1)*FiveEcho.spacing j.s ≤ n ∧
        (n < (16*b+17)*FiveEcho.spacing j.s → x.latch.receiving = true))
      (hi 0) T (inside 0 (by omega)) ⟨aT,le_rfl⟩ (loT 0 (by omega)).le ⟨?_,fun _ => start i c⟩ ?_
    · refine P.2 ?_
      have := ageT i c
      omega
    · have x := ages i c 0 (by omega)
      have y := slot 0
      rw [Nat.add_zero] at y
      omega
    rintro u v hu hv call le up ⟨l,ih⟩
    refine ⟨l.trans le,fun h => ?_⟩
    have r := ih (by omega)
    have hu' := inU c.on l hu
    by_cases cut : heightAt j (completed e).window.y i u = Verdict.gate j.s.Q (FiveEcho.zero j.s.Q (FiveEcho.spacing j.s) (b+1)) 7
    · exact (verdict i c.on c.run u hu' v call cut).mpr ⟨r,yes⟩
    obtain ⟨view,tap,raw,old,new⟩ := follows i c u v call (by omega)
    dsimp only at new old ⊢
    rw [new,FiveEcho.select_open view tap raw (first1.trans l),old]
    · exact r
    by_contra bad
    push Not at bad
    obtain ⟨x,y,z⟩ := away l (le.trans_lt h)
    have w : heightAt j (completed e).window.y i u/FiveEcho.spacing j.s = 16*b+16 := by
      have := bad.1
      omega
    rw [w,bad.2] at z
    exact cut (by rw [gate7,z]; ring)
  -- the row closes
  right
  intro m hm i c
  have R' := strand i c
  have near := ageT i c
  have shut := R'.induct (fun n x => Verdict.gate j.s.Q (FiveEcho.zero j.s.Q (FiveEcho.spacing j.s) (b+1)) 7 < n →
      x.latch.receiving = false) a T ⟨le_rfl,aT⟩ ⟨aT,le_rfl⟩ aT (fun h => by
        have y := small i c.on
        change heightAt j (completed e).window.y i a ≤ _ at y
        omega) (by
    intro u v hu hv call le up ih h
    have hu' := inU c.on (by omega) hu
    by_cases cut : heightAt j (completed e).window.y i u = Verdict.gate j.s.Q (FiveEcho.zero j.s.Q (FiveEcho.spacing j.s) (b+1)) 7
    · by_contra bad
      exact yes ((verdict i c.on c.run u hu' v call cut).mp (Bool.eq_true_of_not_eq_false bad)).2
    have before := ih (by omega)
    by_cases top' : heightAt j (completed e).window.y i u < (16*b+17)*FiveEcho.spacing j.s
    · obtain ⟨view,tap,raw,old,new⟩ := follows i c u v call top'
      dsimp only at new old before ⊢
      rw [new]
      exact FiveEcho.select_shut view tap raw (by omega) (by rw [old]; exact before)
    have := R'.mono u hu' T ⟨aT,le_rfl⟩ hu'.2
    omega) (by omega)
  have clean := R'.induct (fun n x => FiveEcho.zero j.s.Q (FiveEcho.spacing j.s) (b+1) ≤ n → x.narrow 18 = false)
      a T ⟨le_rfl,aT⟩ ⟨aT,le_rfl⟩ aT (fun h => by
        have y := small i c.on
        change heightAt j (completed e).window.y i a ≤ _ at y
        omega) (by
    intro u v hu hv call le up ih h
    by_cases early : heightAt j (completed e).window.y i v ≤ Verdict.gate j.s.Q (FiveEcho.zero j.s.Q (FiveEcho.spacing j.s) (b+1)) 7
    · by_contra bad
      exact yes (veto ⟨i,c.on,c.run,v,hv,h,early,Bool.eq_true_of_not_eq_false bad⟩)
    have hu' := inU c.on (by omega) hu
    have before := ih (by omega)
    have := R'.mono u hu' T ⟨aT,le_rfl⟩ hu'.2
    have top' : heightAt j (completed e).window.y i u < (16*b+17)*FiveEcho.spacing j.s := by omega
    obtain ⟨view,tap,raw,old,new⟩ := follows i c u v call top'
    dsimp only at new old before ⊢
    rw [new,FiveEcho.select_mark view tap raw,old]
    · exact before
    intro bad
    obtain ⟨x,y,z⟩ := away (by omega) top'
    have w : heightAt j (completed e).window.y i u/FiveEcho.spacing j.s = 16*b+16 := by
      have := Nat.mul_le_mul_right (FiveEcho.spacing j.s) (show heightAt j (completed e).window.y i u/FiveEcho.spacing j.s ≤ 16*b+16 by omega)
      by_contra ne
      have := Nat.mul_le_mul_right (FiveEcho.spacing j.s) (show heightAt j (completed e).window.y i u/FiveEcho.spacing j.s+1 ≤ 16*b+16 by omega)
      have := Nat.succ_mul (heightAt j (completed e).window.y i u/FiveEcho.spacing j.s) (FiveEcho.spacing j.s)
      omega
    rw [w,bad] at z
    omega) (by omega)
  have all := FiveEcho.repeated R' (follows i c) (by omega) (by omega) on (t:=hi) (s:=a) (T:=T) ⟨le_rfl,aT⟩ inside
    ⟨aT,le_rfl⟩ (by
      have y := small i c.on
      change heightAt j (completed e).window.y i a ≤ _ at y
      omega) (fun m hm => by
      have x := ages i c m hm
      have y := slot m
      have z := next m
      omega) ⟨by omega,by omega⟩ clean m hm
  have paid : FiveEcho.spacing j.s ≤ heightAt j (completed e).window.y i T := by
    have z : FiveEcho.spacing j.s ≤ (16*b+16)*FiveEcho.spacing j.s := Nat.le_mul_of_pos_left _ (by omega)
    omega
  refine ⟨⟨⟨(le_self_add.trans warm).trans aT,end'.hi⟩,?_,shut,paid⟩,?_,fun k => ⟨fun lane => ?_,?_⟩⟩
  · omega
  · omega
  · have x := all (2*k.toNat+lane.toNat) (by cases k <;> cases lane <;> decide)
    cases k <;> cases lane <;> exact x.symm
  have x := all (4+k.toNat) (by cases k <;> decide)
  cases k <;> exact x.symm

end
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Rule.decides_at
