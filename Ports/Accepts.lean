module

public import Ports.Keep
public import Ports.CalmVote

/-! CLAUDE_1, 24 December 2026. §§8, 18-20. **A group of equal samples away from the strike is accepted.** -/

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
variable {e : j.Task} {q : Six.Schedule (completed e).window} {b i k m : ℕ} {lo hi : ℕ → Time} {a T t : Time}

/-- The six components of the sample which cell `i` holds at date `t`. -/
def held (e : j.Task) (i : ℕ) (t : Time) (r : ℕ) : Bool := FiveEcho.component (Post.memory j e.x i t) r

/-- Cell `i` still listens at date `t`. -/
def listens (e : j.Task) (i : ℕ) (t : Time) : Prop := (Post.memory j e.x i t).latch.receiving = true

theorem Rule.accepts (R : Rule j) (on : b < 32) (cap : captures j.r j.h e.x e.u) (row : members j.r j.h e.x e.u)
    (s : Slots e q b lo hi) (warm : (completed e).window.u+62000000*j.s.high ≤ a) (gap : a+3000*j.s.high ≤ lo 0)
    (end' : Gate (completed e).window q.pivot q.summit (closing j.s b) T) (dry : ¬risk (completed e).window a T)
    (equal : ∀ i < j.s.Q, (∀ m < 16, listens e i (hi m)) → ∀ m < 16, ∀ r < 6, held e i (hi m) r = held e i (hi 0) r) :
    ∀ i < j.s.Q, (Post.memory j e.x i T).latch.receiving = false := by
  have room : 400000000 ≤ j.s.plan.R := le_trans (by decide) (Assembly.receiver.room g)
  obtain ⟨sp,big,bl,comp,_,_⟩ := slot_sizes j
  have step : 100000*j.s.Q ≤ FiveEcho.spacing j.s := by omega
  have z := q.above
  have slot (m : ℕ) : slotAge j.s b m = (16*b+m+1)*FiveEcho.spacing j.s := rfl
  have next (m : ℕ) : (16*b+m+2)*FiveEcho.spacing j.s = (16*b+m+1)*FiveEcho.spacing j.s+FiveEcho.spacing j.s := Nat.succ_mul _ _
  have cl : closing j.s b = (16*b+16)*FiveEcho.spacing j.s+(4096*j.s.Q+j.s.Q)+88*j.s.Q := rfl
  have upTo (m : ℕ) (h : m < 16) : (16*b+m+1)*FiveEcho.spacing j.s ≤ (16*b+16)*FiveEcho.spacing j.s := Nat.mul_le_mul_right _ (by omega)
  have from1 (m : ℕ) : (16*b+1)*FiveEcho.spacing j.s ≤ (16*b+m+1)*FiveEcho.spacing j.s := Nat.mul_le_mul_right _ (by omega)
  have first1 : FiveEcho.spacing j.s ≤ (16*b+1)*FiveEcho.spacing j.s := Nat.le_mul_of_pos_left _ (by omega)
  have top : (16*b+17)*FiveEcho.spacing j.s ≤ 513*FiveEcho.spacing j.s := Nat.mul_le_mul_right _ (by omega)
  have s16 : (16*b+17)*FiveEcho.spacing j.s = (16*b+16)*FiveEcho.spacing j.s+FiveEcho.spacing j.s := Nat.succ_mul _ _
  have slot0 := slot 0
  rw [Nat.add_zero] at slot0
  have order (m) (hm : m < 16) : lo 0 ≤ hi m := ((s 0 (by omega)).1.ordered (s m hm).2 (by
    have := slot m; have := from1 m; omega)).le
  have hiT (m) (hm : m < 16) : hi m ≤ T := ((s m hm).2.ordered end' (by have := slot m; have := upTo m hm; omega)).le
  have fromHi (m) (hm : m < 16) : hi 0 ≤ hi m := by
    rcases Nat.eq_zero_or_pos m with rfl|p
    · exact le_rfl
    refine ((s 0 (by omega)).2.ordered (s m hm).2 ?_).le
    have : (16*b+2)*FiveEcho.spacing j.s ≤ (16*b+m+1)*FiveEcho.spacing j.s := Nat.mul_le_mul_right _ (by omega)
    have := slot m; have := next 0; simp only [Nat.add_zero] at this; omega
  have lT : lo 0 ≤ T := (order 0 (by omega)).trans (hiT 0 (by omega))
  have ua : (completed e).window.u ≤ a := le_self_add.trans warm
  have warm' : (completed e).window.u+62000000*j.s.high ≤ lo 0 := warm.trans (le_self_add.trans gap)
  obtain ⟨S,h2,calm⟩ := z.calm_site room (fun x => Caller.bank (Ribbon.receiver305 g).frame j.n x) lT end'.hi ua gap dry
  have wide := roomy j
  have ip : q.pivot < j.s.Q := Nat.lt_of_succ_lt z.core.inner.2
  -- the whole row has the age of the pivot
  have near (k) (hk : k < j.s.Q) (t) (ht : t ∈ Set.Icc (lo 0) T) :
      heightAt j (completed e).window.y k t ≤ heightAt j (completed e).window.y q.pivot t+j.s.Q ∧
      heightAt j (completed e).window.y q.pivot t ≤ heightAt j (completed e).window.y k t+j.s.Q := by
    have rw' := S.whole (ua.trans (le_self_add.trans gap)) ht (.inr (calm.trans_le ht.1))
    exact ⟨pitch_distance (n:=j.s.Q) rw'.2.1 ip _ hk (by omega) (by omega),
      pitch_distance (n:=j.s.Q) rw'.2.1 hk _ ip (by omega) (by omega)⟩
  have at0 (k) (hk : k < j.s.Q) := near k hk (lo 0) ⟨le_rfl,lT⟩
  have ages (k) (hk : k < j.s.Q) (m) (hm : m < 16) := near k hk (hi m) ⟨order m hm,hiT m hm⟩
  have ageT (k) (hk : k < j.s.Q) := near k hk T ⟨lT,le_rfl⟩
  have g0 := (s 0 (by omega)).1.age
  have gT := end'.age
  have gm (m) (hm : m < 16) := (s m hm).2.age
  have zeroAt : FiveEcho.zero j.s.Q (FiveEcho.spacing j.s) (b+1) = (16*b+16)*FiveEcho.spacing j.s+(4096*j.s.Q+j.s.Q) := by
    unfold FiveEcho.zero; ring
  have gate7 : Verdict.gate j.s.Q (FiveEcho.zero j.s.Q (FiveEcho.spacing j.s) (b+1)) 7 =
      (16*b+16)*FiveEcho.spacing j.s+(4096*j.s.Q+j.s.Q)+84*j.s.Q := by
    rw [zeroAt]; unfold Verdict.gate; ring
  have low0 := upTo 0 (by omega)
  rw [Nat.add_zero] at low0
  have law : S.Law (R.sight (completed e).window) (FiveEcho.zero j.s.Q (FiveEcho.spacing j.s) (b+1)) := by
    intro k u v c l h
    obtain ⟨view,tap,raw,old,side,new⟩ := R.at_call S room row end'.hi warm' c (by omega)
    have key := FiveEcho.obeys (q:=j.s.Q) (step:=FiveEcho.spacing j.s) (b:=b+1) (i:=k) view tap raw (by omega) (by omega)
      ⟨by omega,by omega⟩ l h
    rw [old,← new] at key
    exact ⟨key.mark,fun d n seven lo hi => by rw [key.wave d n seven lo hi,side],key.keep,key.echo,key.shut⟩
  obtain ⟨strand,decide'⟩ := z.calm_judged room cap wide S calm lT end'.hi warm' (fun k hk => by have := at0 k hk; omega)
    (R.honest (completed e).window) law
  have follows (i) : FiveEcho.Follows j.s.Q (FiveEcho.spacing j.s) i
      ((16*b+17)*FiveEcho.spacing j.s) (heightAt j (completed e).window.y i)
      (fun t => Caller.bank (Ribbon.receiver305 g).frame j.n (j.h (point j (completed e).window.y i) t)) (S.call i) := by
    intro u v c h
    obtain ⟨view,tap,raw,old,_,new⟩ := R.at_call S room row end'.hi warm' c (by omega)
    exact ⟨view,tap,raw,old,new⟩
  -- all sixteen samples of a cell agree
  have same (i) (hi' : i < j.s.Q) : ∀ m < 16, ∀ r < 6, held e i (hi m) r = held e i (hi 0) r := by
    by_cases op : listens e i (hi 0)
    · refine equal i hi' fun m hm => ?_
      refine (strand i hi').induct (fun n x => (16*b+1)*FiveEcho.spacing j.s ≤ n ∧
          (n < (16*b+16)*FiveEcho.spacing j.s+4105*j.s.Q → x.latch.receiving = true))
        (hi 0) (hi m) ⟨order 0 (by omega),hiT 0 (by omega)⟩ ⟨order m hm,hiT m hm⟩ (fromHi m hm) ⟨?_,fun _ => op⟩ ?_ |>.2 (by
          have := ages i hi' m hm; have := gm m hm; have := slot m; have := upTo m hm; omega)
      · have := ages i hi' 0 (by omega); have := gm 0 (by omega); omega
      rintro u v hu hv call le up ⟨l,ih⟩
      refine ⟨l.trans le,fun h => ?_⟩
      have cap' : heightAt j (completed e).window.y i u < (16*b+16)*FiveEcho.spacing j.s+4105*j.s.Q := le.trans_lt h
      obtain ⟨view,tap,raw,old,new⟩ := follows i u v call (by omega)
      dsimp only at new old ⊢
      rw [new,FiveEcho.select_open view tap raw (first1.trans l),old]
      · exact ih cap'
      by_contra bad
      push Not at bad
      have x := (Nat.le_div_iff_mul_le (show 0 < FiveEcho.spacing j.s by omega)).mpr l
      have y : heightAt j (completed e).window.y i u/FiveEcho.spacing j.s < 16*b+17 :=
        (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
      have w : heightAt j (completed e).window.y i u/FiveEcho.spacing j.s = 16*b+16 := by
        have := bad.1; omega
      have zz := (Nat.div_add_mod' (heightAt j (completed e).window.y i u) (FiveEcho.spacing j.s)).symm
      rw [w] at zz
      have mod := bad.2
      omega
    intro m hm r hr
    have shut : (Post.memory j e.x i (hi 0)).latch.receiving = false := Bool.eq_false_of_not_eq_true op
    refine (strand i hi').induct (fun n x => (16*b+1)*FiveEcho.spacing j.s ≤ n ∧
        (n < (16*b+16)*FiveEcho.spacing j.s+4105*j.s.Q → x.latch.receiving = false ∧ FiveEcho.component x r = held e i (hi 0) r))
      (hi 0) (hi m) ⟨order 0 (by omega),hiT 0 (by omega)⟩ ⟨order m hm,hiT m hm⟩ (fromHi m hm) ⟨?_,fun _ => ⟨shut,rfl⟩⟩ ?_ |>.2 (by
          have := ages i hi' m hm; have := gm m hm; have := slot m; have := upTo m hm; omega) |>.2
    · have := ages i hi' 0 (by omega); have := gm 0 (by omega); omega
    rintro u v hu hv call le up ⟨l,old'⟩
    refine ⟨l.trans le,fun h => ?_⟩
    have cap' : heightAt j (completed e).window.y i u < (16*b+16)*FiveEcho.spacing j.s+4105*j.s.Q := le.trans_lt h
    obtain ⟨ih,co⟩ := old' cap'
    obtain ⟨view,tap,raw,old,new⟩ := follows i u v call (by omega)
    dsimp only at new old ih co ⊢
    refine ⟨?_,?_⟩
    · rw [new]
      exact FiveEcho.select_shut view tap raw (first1.trans l) (by rw [old]; exact ih)
    rw [new,FiveEcho.select_closed view tap raw (by rw [old]; exact ih) hr,old]
    exact co
  -- so nobody notes a mismatch
  have quiet : ¬∃ y < j.s.Q, ∃ t ∈ Set.Icc (lo 0) T,
      FiveEcho.zero j.s.Q (FiveEcho.spacing j.s) (b+1) ≤ heightAt j (completed e).window.y y t ∧
      heightAt j (completed e).window.y y t ≤ Verdict.gate j.s.Q (FiveEcho.zero j.s.Q (FiveEcho.spacing j.s) (b+1)) 7 ∧
      (Caller.bank (Ribbon.receiver305 g).frame j.n (j.h (point j (completed e).window.y y) t)).narrow 18 = true := by
    rintro ⟨y,hy,t,ht',l,h,bad⟩
    have off := FiveEcho.unmarked (strand y hy) (follows y) (by omega) (by omega) on (t:=hi) (s:=lo 0) (T:=t)
      ⟨le_rfl,lT⟩ (fun m hm => ⟨order m hm,hiT m hm⟩) ht' (by have := at0 y hy; omega) ht'.1
      (fun m hm => by have := ages y hy m hm; have := gm m hm; have := slot m; have := next m; omega)
      ⟨by omega,by omega⟩ (same y hy)
    exact Bool.false_ne_true (off.symm.trans bad)
  intro i hi'
  have past : S.a+S.w < FiveEcho.zero j.s.Q (FiveEcho.spacing j.s) (b+1) := by
    have h1 : S.a ≤ heightAt j (completed e).window.y q.pivot (lo 0) := S.after q.pivot ip (lo 0) ⟨calm.le,lT⟩
    omega
  refine (strand i hi').induct (fun n x => Verdict.gate j.s.Q (FiveEcho.zero j.s.Q (FiveEcho.spacing j.s) (b+1)) 7 < n →
      x.latch.receiving = false) (lo 0) T ⟨le_rfl,lT⟩ ⟨lT,le_rfl⟩ lT (fun h => by have := at0 i hi'; omega) ?_ (by
        have := ageT i hi'; omega)
  intro u v hu hv call le up ih h
  have hu' : u ∈ Set.Icc (lo 0) T := hu.resolve_right fun early => by
    have x := early (lo 0) ⟨le_rfl,lT⟩
    have := at0 i hi'; omega
  by_cases cut : heightAt j (completed e).window.y i u = Verdict.gate j.s.Q (FiveEcho.zero j.s.Q (FiveEcho.spacing j.s) (b+1)) 7
  · by_contra bad
    exact quiet ((decide' past i hi' u hu' v call cut).mp (Bool.eq_true_of_not_eq_false bad)).2
  have before := ih (by omega)
  obtain ⟨view,tap,raw,old,new⟩ := follows i u v call (by
    have := ageT i hi'
    have := (strand i hi').mono u hu' T ⟨lT,le_rfl⟩ hu'.2
    omega)
  dsimp only at new old before ⊢
  rw [new]
  exact FiveEcho.select_shut view tap raw (by omega) (by rw [old]; exact before)

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Rule.accepts
