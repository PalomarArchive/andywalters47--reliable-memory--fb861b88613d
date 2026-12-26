module

public import Ports.Field
public import Ports.Site
public import Ports.FiveEcho
public import Suffix23

/-! CLAUDE_1, 24 December 2026. §§8.6, 16.4, 17.2, 19.4. **The dates of the samples.** The age of the pivot of a struck window
rises by at most one in 132 lower dwells, up to one bounded sum for the strike. The samples of a group stand 256 blind spans of
ages apart. So the dates at which the pivot reaches them are a `Calendar`: early in the period, and 1002 blind spans apart.
Nothing here depends on the receiver's program. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {e : ℝ} {j : Stage p e}
  {o x y : ℤ} {a b t u v w : Time} {i k n : ℕ}
set_option maxHeartbeats 1600000

/-- `BodyStrip.climbs` for a strip which is clean only near the row. -/
theorem RimStrip.climbs (body : j.RimStrip o a b i) (on : n < j.s.Q) (late : EarlyStrip.margin j a ≤ w)
    (wt : w ≤ t) (tb : t ≤ b) :
    ∃ K : ℕ, 132*(stateRow j.r j.h o t n).age.val ≤ 132*(stateRow j.r j.h o w n).age.val+400+K ∧
      w+(K:Time)*j.s.low ≤ t := by
  have H : 0 < j.s.high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  obtain ⟨v,vt,sw,same,_⟩ := latest j.ground.regular.right j.ground.regular.finite (Nineteen.place j.s o n) t
  rcases le_or_gt v w with vw|wv
  · refine ⟨0,?_,by rwa [Nat.cast_zero,zero_mul,add_zero]⟩
    have eq : j.h (Nineteen.place j.s o n) w = j.h (Nineteen.place j.s o n) t := by
      by_contra ne
      obtain ⟨c,wc,ct,cs,_⟩ := firstExit (P:=fun s => s = j.h (Nineteen.place j.s o n) w)
        (x:=Nineteen.place j.s o n) j.ground.regular.right j.ground.regular.finite wt rfl (fun h => ne h.symm)
      have := (‹∀ t', t' ≤ t → switch j.h _ t' → t' ≤ v› c ct cs)
      exact (wc.trans_le this).not_ge vw
    have eq' : stateRow j.r j.h o w n = stateRow j.r j.h o t n := congrArg j.r.state eq
    rw [eq']
    omega
  have aw : a+2817*j.s.high < w := lt_of_lt_of_le (add_lt_add_right
    (mul_lt_mul_of_pos_right (by norm_num) H) _) late
  have run : MemberRun j.A (Nineteen.place j.s o n) w v := by
    refine ⟨j.ground,wv.le,fun z h => ((body.rows z ⟨le_self_add.trans (aw.le.trans h.1),h.2.trans (vt.trans tb)⟩).2.2 n on).2,
      fun z h => body.safe n on z ⟨le_self_add.trans (aw.le.trans h.1),h.2.trans (vt.trans tb)⟩⟩
  have free : ∀ z ∈ Set.Ico w v, (j.A.F (j.h (Nineteen.place j.s o n) z)).frozen.val = 0 := by
    intro z h
    exact j.thawed_rim (body.dry) body.safe (fun t d => (body.rows t d).cohort) (aw.trans_le h.1)
      (h.2.le.trans (vt.trans tb)) (j.rim_self on)
      (j.row_resident (body.rows z ⟨le_self_add.trans (aw.le.trans h.1),h.2.le.trans (vt.trans tb)⟩) on)
  obtain ⟨ps,q⟩ := Stage.to_switch run free sw
  obtain ⟨zero,amount⟩ := Stage.Tick.total q
  change ((j.A.F (j.h (Nineteen.place j.s o n) v)).age.val:ℤ)-(j.A.F (j.h (Nineteen.place j.s o n) w)).age.val ≤ _ at amount
  have d := Fifteen.partial_cost j.A j.c.wait q
  rw [zero] at d
  refine ⟨ps.length-(delta+1),?_,?_⟩
  · have eq : (stateRow j.r j.h o t n).age.val = (j.A.F (j.h (Nineteen.place j.s o n) v)).age.val := by
      exact congrArg (fun s => (j.r.state s).age.val) same
    have eq' : (stateRow j.r j.h o w n).age.val = (j.A.F (j.h (Nineteen.place j.s o n) w)).age.val := rfl
    rw [eq,eq']
    norm_num [p₁,p₀,delta] at d ⊢
    omega
  have cost : TraceBudget j.A ⟨_,w⟩ ps ⟨_,v⟩ :=
    ⟨Fifteen.weaken q (fun _ _ k => .inl (.inl k.upright)),(Stage.Tick.count q).1.trans (by omega)⟩
  have elapsed := Fifteen.full_time _ cost (Fifteen.weaken q (fun _ _ k => k.dwell))
    (Fifteen.weaken q (fun _ _ k => k.no_transfer))
  exact elapsed.trans vt


end
end Gacs.Paper.Frontier.Stage

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
section
variable {D : Design} {δ : ℝ} {j : Stage D δ} {e : j.RecoveryWindow} {i m n c d : ℕ} {σ a b r w t v : Time}

/-- From `a` to `b` the age of column `i` rises by at most one in 132 lower dwells, up to `c`. -/
def Slow (e : j.RecoveryWindow) (i c : ℕ) (a b : Time) : Prop :=
  ∃ K : ℕ, 132*heightAt j e.y i b ≤ 132*heightAt j e.y i a+c+K ∧ a+(K:Time)*j.s.low ≤ b

theorem Slow.refl (e : j.RecoveryWindow) (i : ℕ) (a : Time) : Slow e i 0 a a := ⟨0,by omega,by simp⟩

theorem Slow.trans (x : Slow e i c a b) (y : Slow e i d b r) : Slow e i (c+d) a r := by
  obtain ⟨K,h,l⟩ := x
  obtain ⟨M,h',l'⟩ := y
  refine ⟨K+M,by omega,?_⟩
  rw [Nat.cast_add,add_mul,← add_assoc]
  exact (add_le_add_left l _).trans l'

theorem Slow.more (x : Slow e i c a b) (h : c ≤ d) : Slow e i d a b := by
  obtain ⟨K,p,l⟩ := x
  exact ⟨K,by omega,l⟩

theorem Ascent.brief (z : Ascent e i σ) (ua : e.u ≤ a) (ab : a ≤ b) (bσ : b ≤ σ) (len : b ≤ a+(n:Time)*j.s.high) :
    Slow e i (132*(2*n+2)) a b := by
  have drift := j.body_drift (n:=n) (z.life.during ua ab bσ) len
    (fun t h => (z.measured t ⟨ua.trans h.1,h.2.trans bσ⟩).2.1)
  change heightAt j e.y i b ≤ heightAt j e.y i a+2*n+2 at drift
  exact ⟨0,by omega,by simpa using ab⟩

theorem Ascent.dry (z : Ascent e i σ) (room : 400000000 ≤ j.s.plan.R) (ua : e.u ≤ a) (ab : a ≤ b) (bσ : b ≤ σ)
    (no : ¬risk e a b) : Slow e i 745144 a b := by
  rcases le_total b (a+((2820:ℕ):Time)*j.s.high) with h|h
  · exact (z.brief ua ab bσ h).more (by norm_num)
  have s := (z.calm room ua bσ no).1
  have on : i < j.s.Q := Nat.lt_of_succ_lt s.inside.2
  have first := z.brief ua (le_self_add) (h.trans bσ) (le_refl (a+((2820:ℕ):Time)*j.s.high))
  obtain ⟨K,x,y⟩ := s.climbs on (by unfold EarlyStrip.margin; norm_num) h le_rfl
  exact (first.trans (d:=400) ⟨K,x,y⟩).more (by norm_num)

/-- **The pivot of a struck window ages slowly.** -/
theorem Ascent.slow (z : Ascent e i σ) (room : 400000000 ≤ j.s.plan.R) (ua : e.u ≤ a) (ab : a ≤ b) (bσ : b ≤ σ) :
    Slow e i 20000000000 a b := by
  by_cases h : risk e a b
  swap
  · exact (z.dry room ua ab bσ h).more (by norm_num)
  obtain ⟨v,hit,soon,recent⟩ := h
  have pos : 0 < (j.s.high:ℝ) := NNReal.coe_pos.mpr (j.M.P.pos.trans_le j.M.P.ordered)
  have near {w : Time} (h : smudge j.s j.L j.h e.y e.a w) : w < v+15*j.s.high ∧ v < w+15*j.s.high := by
    have x := abs_lt.mp (Twenty.brief j.r j.h e.guarded h hit)
    constructor <;> (rify; linarith only [x.1,x.2])
  obtain ⟨p,ap,pb,vp,one⟩ : ∃ p, a ≤ p ∧ p ≤ b ∧ v ≤ p+20*j.s.high ∧ p ≤ v+60000000*j.s.high ∧ Slow e i 745144 a p := by
    rcases le_total v (a+20*j.s.high) with h|h
    · exact ⟨a,le_rfl,ab,h,recent,(Slow.refl e i a).more (by norm_num)⟩
    obtain ⟨p,eq⟩ : ∃ p, p+20*j.s.high = v := ⟨v-20*j.s.high,tsub_add_cancel_of_le (le_add_self.trans h)⟩
    have ap : a ≤ p := by rify at h eq ⊢; linarith only [h,eq]
    have pb : p ≤ b := by rify at soon eq ⊢; linarith only [soon,eq,pos]
    refine ⟨p,ap,pb,eq.ge,by rify at eq ⊢; linarith only [eq,pos],z.dry room ua ap (pb.trans bσ) ?_⟩
    rintro ⟨w,h',s',_⟩
    have := (near h').2
    rify at this s' eq; linarith only [this,s',eq,pos]
  obtain ⟨pv,one⟩ := one
  rcases le_total b (v+60000020*j.s.high) with h|h
  · have two := z.brief (n:=60000040) (ua.trans ap) pb bσ (by
      push_cast; rify at h vp ⊢; linarith only [h,vp])
    exact (one.trans two).more (by norm_num)
  have pr : p ≤ v+60000020*j.s.high := by rify at pv ⊢; linarith only [pv,pos]
  have two := z.brief (n:=60000040) (ua.trans ap) pr (h.trans bσ) (by
    push_cast; rify at vp ⊢; linarith only [vp])
  have three := z.dry room (ua.trans (ap.trans pr)) h bσ (by
    rintro ⟨w,h',_,s'⟩
    have := (near h').1
    rify at this s'; linarith only [this,s',pos])
  exact ((one.trans two).trans three).more (by norm_num)

/-- The pivot takes every age from one row length on. -/
theorem Ascent.age (z : Ascent e i σ) (low : j.s.Q ≤ n) (top : n+6*j.s.Q < j.s.U) : ∃ a, Gate e i σ n a := by
  have start : heightAt j e.y i e.u < n := by have := z.start; omega
  have stop : n < heightAt j e.y i σ := by
    have late := z.summit
    change n < (stateRow j.r j.h e.y σ i).age.val
    unfold Stage.beforeEnd at late
    omega
  let P := fun c => (j.A.F c).age.val < n
  obtain ⟨a,ua,last,_,high,earlier⟩ := Seventeen.firstExit (P:=P) (x:=point j e.y i)
    j.ground.regular.right j.ground.regular.finite z.life.first start (not_lt.mpr stop.le)
  have exactAge : heightAt j e.y i a ≤ n := by
    by_contra! big
    have run := z.life.during le_rfl ua.le last
    obtain ⟨b,c,ub,ca,call,before,_⟩ := sourceAt run
      (fun u l => (z.measured _ ⟨l.1,l.2.trans last⟩).2.1)
      n 0 (fun _ => ()) (fun _ => ()) (by
        intro g i l change
        obtain ⟨w,act,eq⟩ := PairGrid.active (A:=j.A) g run l change
        exact ⟨w,act,eq,fun _ => (ite_self _).symm⟩)
      start big
    exact (show heightAt j e.y i b < n from earlier b ub.le (call.before.trans_le ca)).ne before
  have eq := exactAge.antisymm (le_of_not_gt high)
  exact ⟨a,ua,lt_of_le_of_ne last (fun same => stop.ne (same ▸ eq.symm)),eq,earlier⟩

end
section
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task} {b m n : ℕ} {lo hi : ℕ → Time} {t : Time}
open Cradle.Glass

/-- The first age of sample `m` of group `b`. -/
def slotAge (s : Level) (b m : ℕ) : ℕ := (16*b+m+1)*FiveEcho.spacing s

/-- The dates of the sixteen samples of group `b`, read off the pivot: with a margin of four and more row lengths, all
columns pass the listening ages of sample `m` between `lo m` and `hi m`. -/
def Slots (e : j.Task) (q : Six.Schedule (completed e).window) (b : ℕ) (lo hi : ℕ → Time) : Prop :=
  ∀ m < 16, Gate (completed e).window q.pivot q.summit (slotAge j.s b m-4*j.s.Q) (lo m) ∧
    Gate (completed e).window q.pivot q.summit (slotAge j.s b m+4100*j.s.Q) (hi m)

theorem slot_sizes (j : Stage (Assembly.receiver.design g) g.val) :
    256*Thrust.blindAges j.s ≤ FiveEcho.spacing j.s ∧ 100000000000000000000000000000000 ≤ j.s.Q ∧
    10000000000000000000000000000000000000000*j.s.Q ≤ Thrust.blindAges j.s ∧
    1000*(512*FiveEcho.spacing j.s+5000*j.s.Q) ≤ j.s.compute ∧ 1000*(j.s.plan.R*j.s.Q) ≤ j.s.compute ∧
    2*j.s.compute ≤ j.s.U := by
  obtain ⟨a,_,_,_⟩ := Thrust.shares j
  have k : 70368744177664 ≤ j.s.plan.K := (by decide : 70368744177664 ≤ 2^46).trans (Ribbon.receiver305 g).cost.ge
  have r : 10000000000000000000000000000000000000000 ≤ j.s.plan.R :=
    (by decide : 10000000000000000000000000000000000000000 ≤ Lift21.wideEnough).trans (Assembly.receiver.room g)
  have p : 1 ≤ j.s.next.P := (Eleven.lengths j.s.plan (j.s.n+1)).2.2.1
  have R := Nat.le_mul_of_pos_right j.s.plan.R p
  generalize eJ : j.s.plan.R*j.s.next.P = J at R
  have ec : j.s.compute = j.s.plan.K*(J*j.s.Q) := by unfold Level.compute; rw [← eJ]; ring
  have one : 70368744177664*(J*j.s.Q) ≤ j.s.compute := ec ▸ Nat.mul_le_mul_right _ k
  have two : 10000000000000000000000000000000000000000*(j.s.plan.K*j.s.Q) ≤ j.s.compute := by
    rw [ec,show j.s.plan.K*(J*j.s.Q) = J*(j.s.plan.K*j.s.Q) by ring]
    exact Nat.mul_le_mul_right _ (r.trans R)
  have three := Nat.mul_le_mul_right j.s.Q R
  have four := Nat.mul_le_mul_right j.s.Q (r.trans R)
  have es : FiveEcho.spacing j.s = 256*(j.s.plan.K*j.s.Q+J*j.s.Q+j.s.Q) := by
    unfold FiveEcho.spacing; rw [eJ]; ring
  have eb : Thrust.blindAges j.s = J*j.s.Q+j.s.plan.K*j.s.Q := by unfold Thrust.blindAges Live.margin; rw [eJ]
  have u : 2*j.s.compute ≤ j.s.U := by
    have := (stages j.s).2.2
    have pr : j.s.process = j.s.compute+j.s.compute := by unfold Level.process Level.compute; rfl
    omega
  refine ⟨by omega,Debit.broadWidth j,a,by omega,by omega,u⟩

/-- The dates are there. -/
theorem slots (z : Six.Schedule (completed e).window) (on : b < 32) : ∃ lo hi, Slots e z b lo hi := by
  obtain ⟨_,q,_,c,_,u⟩ := slot_sizes j
  have age (m) (hm : m < 16) : FiveEcho.spacing j.s ≤ slotAge j.s b m ∧ slotAge j.s b m ≤ 512*FiveEcho.spacing j.s :=
    ⟨Nat.le_mul_of_pos_left _ (by omega),Nat.mul_le_mul_right _ (by omega)⟩
  have s5 : 5*j.s.Q ≤ FiveEcho.spacing j.s := by
    obtain ⟨x,_,y,_⟩ := slot_sizes j
    omega
  have one (m) (hm : m < 16) := z.above.age (n:=slotAge j.s b m-4*j.s.Q) (by have := age m hm; omega) (by have := age m hm; omega)
  have two (m) (hm : m < 16) := z.above.age (n:=slotAge j.s b m+4100*j.s.Q) (by have := age m hm; omega) (by have := age m hm; omega)
  refine ⟨fun m => if h : m < 16 then (one m h).choose else 0,fun m => if h : m < 16 then (two m h).choose else 0,
    fun m h => ?_⟩
  simp only [h,dite_true]
  exact ⟨(one m h).choose_spec,(two m h).choose_spec⟩

theorem slot_gap {i : ℕ} {σ a c : Time} {x y : ℕ} (z : Ascent (completed e).window i σ)
    (ua : (completed e).window.u ≤ a) (ac : a ≤ c) (cσ : c ≤ σ) (ha : heightAt j (completed e).window.y i a ≤ x)
    (hc : y ≤ heightAt j (completed e).window.y i c) (far : x+200*Thrust.blindAges j.s ≤ y) :
    a+(1002*Thrust.arc j.s+40*j.s.high) < c := by
  obtain ⟨_,q,b,_⟩ := slot_sizes j
  obtain ⟨K,h,l⟩ := z.slow (Stage.passage_room j.s (Assembly.receiver.room g) |> fun _ =>
    le_trans (by decide) (Assembly.receiver.room g)) ua ac cσ
  have big : 26000*Thrust.blindAges j.s ≤ K := by omega
  have big' : (26000:Time)*(Thrust.blindAges j.s:Time) ≤ K := by exact_mod_cast big
  have one : (40:Time) ≤ (Thrust.blindAges j.s:Time) := by exact_mod_cast (show 40 ≤ Thrust.blindAges j.s by omega)
  have ratio := (limits j.s).2.2.2.2
  have pos := (limits j.s).2.2.1
  have pay := mul_le_mul_of_nonneg_right big' pos.le
  unfold Thrust.arc
  generalize (Thrust.blindAges j.s:Time) = B at *
  have x1 := mul_le_mul_of_nonneg_left ratio (zero_le (a:=B))
  have x2 := mul_le_mul_of_nonneg_right one (zero_le (a:=j.s.high))
  have B0 : 0 < B := lt_of_lt_of_le (by norm_num) one
  have x3 := mul_pos B0 pos
  rify at l pay x1 x2 x3 ⊢
  linarith only [l,pay,x1,x2,x3]

/-- **The dates of the samples are a calendar.** -/
theorem Slots.calendar {z₀ : Six.Schedule (completed e).window} (gates : Slots e z₀ b lo hi) (on : b < 32) (init : j.startBirth)
    (wide : Twenty.guarded j.r j.h e.x e.a true) :
    Thrust.Calendar e lo hi ∧ e.u+1002*Thrust.arc j.s ≤ lo 0 ∧
      ∀ r, r+1 < 16 → hi r+(1002*Thrust.arc j.s+40*j.s.high) < lo (r+1) := by
  have z := z₀.above
  obtain ⟨sp,q,bl,c,rq,u⟩ := slot_sizes j
  have first (m : ℕ) : FiveEcho.spacing j.s ≤ slotAge j.s b m := Nat.le_mul_of_pos_left _ (by omega)
  have step (m : ℕ) : slotAge j.s b (m+1) = slotAge j.s b m+FiveEcho.spacing j.s := by unfold slotAge; ring
  have start := z.start
  have order (m) (h : m < 16) : lo m ≤ hi m := ((gates m h).1.ordered (gates m h).2 (by omega)).le
  have apart (r) (h : r+1 < 16) : hi r+(1002*Thrust.arc j.s+40*j.s.high) < lo (r+1) := by
    have x := (gates r (by omega)).2
    have y := (gates (r+1) h).1
    have st := step r
    exact slot_gap z x.lo.le (x.ordered y (by omega)).le y.hi.le x.age.le y.age.ge (by omega)
  have zero : (completed e).window.u+(1002*Thrust.arc j.s+40*j.s.high) < lo 0 := by
    have y := (gates 0 (by omega)).1
    have f := first 0
    exact slot_gap z le_rfl y.lo.le y.hi.le le_rfl y.age.ge (by omega)
  have mono (r m) (h : r < m) (hm : m < 16) : hi r+1002*Thrust.arc j.s ≤ lo m := by
    induction m with
    | zero => omega
    | succ m ih =>
      have a := apart m hm
      have a' : hi m+1002*Thrust.arc j.s ≤ lo (m+1) := (add_le_add_right le_self_add _).trans a.le
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with l|l
      · exact (ih l (by omega)).trans ((order m (by omega)).trans (le_self_add.trans a'))
      rwa [l]
  refine ⟨⟨order,mono,?_⟩,(add_le_add_right le_self_add _).trans zero.le,apart⟩
  intro m hm t ht
  have x := (gates m hm).1
  have y := (gates m hm).2
  refine ⟨x.lo.trans_le ht.1,ht.2.trans ?_⟩
  -- the rest of the period is long
  obtain ⟨K,h,l⟩ := z.slow (le_trans (by decide) (Assembly.receiver.room g)) y.lo.le y.hi.le le_rfl
  have top : slotAge j.s b m ≤ 512*FiveEcho.spacing j.s := Nat.mul_le_mul_right _ (by omega)
  have last := z.summit
  change ¬(heightAt j (completed e).window.y z₀.pivot z₀.summit+6*j.s.Q < j.s.U) at last
  have ha := y.age
  have pf := (period_factors j.s.plan.large j.s.n).1
  rw [Twelve.elapsed] at pf
  change _+j.s.plan.R*j.s.Q = _ at pf
  have pro : 18*loFactor j.s.plan.R j.s.n ≤ 19*K := by norm_num [Twelve.p₁,Twelve.p₀] at pf ⊢; omega
  have bnd : 18*j.s.next.low ≤ 19*(K:Time)*j.s.low := by
    change 18*(↑(Eleven.lower j.s.plan.R (j.s.n+1)):Time) ≤ _
    rw [Eleven.lower,mul_comm (Eleven.lower j.s.plan.R j.s.n),Nat.cast_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast pro) zero_le
  have right : z₀.summit ≤ e.u+j.s.next.high := z.date.2.trans (Suffix23.upper init wide)
  have ratio : 1000000*j.s.next.high ≤ 1000071*j.s.next.low := by
    unfold Level.high Level.low
    exact_mod_cast (Layout.tight j.s.plan (j.s.n+1))
  rify at l bnd right ratio ⊢
  linarith only [l,bnd,right,ratio,NNReal.coe_nonneg j.s.next.low]

end
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Slots.calendar
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.slots
