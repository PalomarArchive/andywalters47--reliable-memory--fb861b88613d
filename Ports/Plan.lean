module

public import Ports.Keep

/-! CLAUDE_1, 24 December 2026. §§8, 17.2, 19.2. **The dates of all 32 groups.** Each group has a date before its first sample, its
sixteen samples, and a date after its vote, all read off the pivot. Taken group by group they are again a calendar. -/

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
variable {e : j.Task} {q : Six.Schedule (completed e).window} {b c i k m n : ℕ} {lo hi : ℕ → Time} {s t : Time} {x y : ℕ → ℕ}

/-- **Dates at early ages are soon.** -/
theorem gate_soon (y : Gate (completed e).window q.pivot q.summit n t) (_low : j.s.Q ≤ n) (small : n ≤ 514*FiveEcho.spacing j.s)
    (init : j.startBirth) (wide : Twenty.guarded j.r j.h e.x e.a true) : MailTime.soon g j e t := by
  have z := q.above

  obtain ⟨sp,big,bl,co,rq,u⟩ := slot_sizes j
  refine ⟨y.lo,?_⟩
  -- the rest of the period is long
  obtain ⟨K,h,l⟩ := z.slow (le_trans (by decide) (Assembly.receiver.room g)) y.lo.le y.hi.le le_rfl
  have last := z.summit
  change ¬(heightAt j (completed e).window.y q.pivot q.summit+6*j.s.Q < j.s.U) at last
  have ha := y.age
  have pf := (period_factors j.s.plan.large j.s.n).1
  rw [Twelve.elapsed] at pf
  change _+j.s.plan.R*j.s.Q = _ at pf
  have pro : 18*loFactor j.s.plan.R j.s.n ≤ 19*K := by norm_num [Twelve.p₁,Twelve.p₀] at pf ⊢; omega
  have bnd : 18*j.s.next.low ≤ 19*(K:Time)*j.s.low := by
    change 18*(↑(Eleven.lower j.s.plan.R (j.s.n+1)):Time) ≤ _
    rw [Eleven.lower,mul_comm (Eleven.lower j.s.plan.R j.s.n),Nat.cast_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast pro) zero_le
  have right : q.summit ≤ e.u+j.s.next.high := z.date.2.trans (Suffix23.upper init wide)
  have ratio : 1000000*j.s.next.high ≤ 1000071*j.s.next.low := by
    unfold Level.high Level.low
    exact_mod_cast (Layout.tight j.s.plan (j.s.n+1))
  rify at l bnd right ratio ⊢
  linarith only [l,bnd,right,ratio,NNReal.coe_nonneg j.s.next.low]


/-- **Dates at separated ages are a calendar.** -/
theorem gates_calendar (gates : ∀ r < 16, Gate (completed e).window q.pivot q.summit (x r) (lo r) ∧
      Gate (completed e).window q.pivot q.summit (y r) (hi r)) (xy : ∀ r < 16, x r < y r)
    (gap : ∀ r, r+1 < 16 → y r+200*Thrust.blindAges j.s ≤ x (r+1)) (start : 201*Thrust.blindAges j.s ≤ x 0)
    (small : ∀ r < 16, y r ≤ 514*FiveEcho.spacing j.s) (init : j.startBirth)
    (wide : Twenty.guarded j.r j.h e.x e.a true) :
    Thrust.Calendar e lo hi ∧ e.u+1002*Thrust.arc j.s ≤ lo 0 ∧
      ∀ r, r+1 < 16 → hi r+(1002*Thrust.arc j.s+40*j.s.high) < lo (r+1) := by
  have z := q.above
  obtain ⟨sp,big,bl,co,rq,u⟩ := slot_sizes j
  have order (m) (h : m < 16) : lo m ≤ hi m := ((gates m h).1.ordered (gates m h).2 (xy m h)).le
  have apart (r) (h : r+1 < 16) : hi r+(1002*Thrust.arc j.s+40*j.s.high) < lo (r+1) := by
    have x := (gates r (by omega)).2
    have y := (gates (r+1) h).1
    have st := gap r h
    exact slot_gap z x.lo.le (x.ordered y (by omega)).le y.hi.le x.age.le y.age.ge (by omega)
  have begin' := z.start
  have zero : (completed e).window.u+(1002*Thrust.arc j.s+40*j.s.high) < lo 0 := by
    have y := (gates 0 (by omega)).1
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
  have x' := (gates m hm).1
  have y' := gate_soon (gates m hm).2 (by
    have := xy m hm
    have : 200*Thrust.blindAges j.s ≤ y m := by
      rcases Nat.eq_zero_or_pos m with rfl|p
      · omega
      obtain ⟨l,rfl⟩ : ∃ l, m = l+1 := ⟨m-1,by omega⟩
      have := gap l hm; omega
    omega) (small m hm) init wide
  exact ⟨x'.lo.trans_le ht.1,ht.2.trans y'.2⟩

/-- The age before group `b`: eight row lengths before its first sample. -/
def opening (s : Level) (b : ℕ) : ℕ := (16*b+1)*FiveEcho.spacing s-8*s.Q

/-- The dates of all groups. -/
structure Plan (e : j.Task) (q : Six.Schedule (completed e).window) (P T : ℕ → Time) (L H : ℕ → ℕ → Time) : Prop where
  pre : ∀ b < 32, Gate (completed e).window q.pivot q.summit (opening j.s b) (P b)
  slots : ∀ b < 32, Slots e q b (L b) (H b)
  post : ∀ b < 32, Gate (completed e).window q.pivot q.summit (closing j.s b) (T b)

theorem spaces (j : Stage (Assembly.receiver.design g) g.val) (on : b < 32) :
    FiveEcho.spacing j.s ≤ (16*b+1)*FiveEcho.spacing j.s ∧ (16*b+1)*FiveEcho.spacing j.s+15*FiveEcho.spacing j.s = (16*b+16)*FiveEcho.spacing j.s ∧
    (16*b+16)*FiveEcho.spacing j.s ≤ 512*FiveEcho.spacing j.s := by
  refine ⟨Nat.le_mul_of_pos_left _ (by omega),by ring,Nat.mul_le_mul_right _ (by omega)⟩

theorem plan (q : Six.Schedule (completed e).window) : ∃ P T L H, Plan e q P T L H := by
  obtain ⟨sp,big,bl,co,rq,u⟩ := slot_sizes j
  have one (b) (on : b < 32) := q.above.age (n:=opening j.s b)
    (by obtain ⟨a,_,c⟩ := spaces j on; unfold opening; omega) (by obtain ⟨a,_,c⟩ := spaces j on; unfold opening; omega)
  have two (b) (on : b < 32) := slots q on
  have three (b) (on : b < 32) := q.above.age (n:=closing j.s b)
    (by obtain ⟨a,_,c⟩ := spaces j on; unfold closing; omega) (by obtain ⟨a,_,c⟩ := spaces j on; unfold closing; omega)
  refine ⟨fun b => if h : b < 32 then (one b h).choose else 0,fun b => if h : b < 32 then (three b h).choose else 0,
    fun b => if h : b < 32 then (two b h).choose else 0,fun b => if h : b < 32 then (two b h).choose_spec.choose else 0,
    fun b h => ?_,fun b h => ?_,fun b h => ?_⟩
  · simp only [h,dite_true]; exact (one b h).choose_spec
  · simp only [h,dite_true]; exact (two b h).choose_spec.choose_spec
  simp only [h,dite_true]; exact (three b h).choose_spec

variable {P T : ℕ → Time} {L H : ℕ → ℕ → Time}

/-- The groups follow each other at the distance the counting of neighbours needs. -/
theorem Plan.apart (p : Plan e q P T L H) (bc : b < c) (hc : c < 32) : T b+(1002*Thrust.arc j.s+40*j.s.high) < P c := by
  obtain ⟨sp,big,bl,co,rq,u⟩ := slot_sizes j
  have x := p.post b (by omega)
  have y := p.pre c hc
  have far : closing j.s b+200*Thrust.blindAges j.s < opening j.s c := by
    have h : (16*b+17)*FiveEcho.spacing j.s ≤ (16*c+1)*FiveEcho.spacing j.s := Nat.mul_le_mul_right _ (by omega)
    have : (16*b+17)*FiveEcho.spacing j.s = (16*b+16)*FiveEcho.spacing j.s+FiveEcho.spacing j.s := Nat.succ_mul _ _
    unfold closing opening; omega
  exact slot_gap q.above x.lo.le (x.ordered y (by omega)).le y.hi.le x.age.le y.age.ge far.le

/-- Before the first sample there is time for the row to settle. -/
theorem Plan.settle (p : Plan e q P T L H) (on : b < 32) : P b+3000*j.s.high ≤ L b 0 := by
  obtain ⟨sp,big,bl,co,rq,u⟩ := slot_sizes j
  obtain ⟨a,_,_⟩ := spaces j on
  have x := p.pre b on
  have y := (p.slots b on 0 (by omega)).1
  have s0 : slotAge j.s b 0 = (16*b+1)*FiveEcho.spacing j.s := rfl
  have ox := x.age
  have oy := y.age
  unfold opening at ox
  obtain ⟨K,h,l⟩ := q.above.slow (le_trans (by decide) (Assembly.receiver.room g)) x.lo.le (x.ordered y (by unfold opening; omega)).le y.hi.le
  have many : 6000 ≤ K := by omega
  have many' : (6000:Time) ≤ K := by exact_mod_cast many
  have ratio := (limits j.s).2.2.2.2
  have pay := mul_le_mul_of_nonneg_right many' (zero_le (a:=j.s.low))
  rify at l ratio pay ⊢
  linarith only [l,ratio,pay,NNReal.coe_nonneg j.s.low]

/-- The row has settled long before any group. -/
theorem Plan.far (p : Plan e q P T L H) (on : b < 32) : (completed e).window.u+1002*Thrust.arc j.s < P b := by
  obtain ⟨sp,big,bl,co,rq,u⟩ := slot_sizes j
  obtain ⟨a,_,_⟩ := spaces j on
  have start := q.above.start
  have y := p.pre b on
  refine lt_of_le_of_lt (add_le_add_right le_self_add _) (slot_gap q.above le_rfl y.lo.le y.hi.le le_rfl y.age.ge ?_)
  unfold opening; omega

theorem Plan.warm (p : Plan e q P T L H) (on : b < 32) : (completed e).window.u+1000000000*j.s.high ≤ P b := by
  obtain ⟨one,half,big,_⟩ := Thrust.arc_sizes j
  have h := p.far on
  rify at one half big h ⊢
  linarith only [one,half,big,h]

theorem Plan.inside (p : Plan e q P T L H) (on : b < 32) (hm : m < 16) : L b 0 ≤ L b m ∧ L b m ≤ H b m ∧ H b m ≤ T b := by
  obtain ⟨sp,big,bl,co,rq,u⟩ := slot_sizes j
  have g := p.slots b on m hm
  have g0 := p.slots b on 0 (by omega)
  have s (m : ℕ) : slotAge j.s b m = (16*b+m+1)*FiveEcho.spacing j.s := rfl
  have up : (16*b+m+1)*FiveEcho.spacing j.s ≤ (16*b+16)*FiveEcho.spacing j.s := Nat.mul_le_mul_right _ (by omega)
  have one : FiveEcho.spacing j.s ≤ (16*b+m+1)*FiveEcho.spacing j.s := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨?_,(g.1.ordered g.2 (by omega)).le,(g.2.ordered (p.post b on) (by have := s m; unfold closing; omega)).le⟩
  rcases Nat.eq_zero_or_pos m with rfl|pos
  · exact le_rfl
  refine (g0.1.ordered g.1 ?_).le
  have : slotAge j.s b m = slotAge j.s b 0+m*FiveEcho.spacing j.s := by unfold slotAge; ring
  have : FiveEcho.spacing j.s ≤ m*FiveEcho.spacing j.s := Nat.le_mul_of_pos_left _ pos
  have : FiveEcho.spacing j.s ≤ slotAge j.s b 0 := Nat.le_mul_of_pos_left _ (by omega)
  omega

theorem Plan.soon (p : Plan e q P T L H) (on : b < 32) (init : j.startBirth)
    (wide : Twenty.guarded j.r j.h e.x e.a true) : MailTime.soon g j e (T b) := by
  obtain ⟨sp,big,bl,co,rq,u⟩ := slot_sizes j
  obtain ⟨a,_,c⟩ := spaces j on
  exact gate_soon (p.post b on) (by unfold closing; omega) (by unfold closing; omega) init wide

/-- Sixteen successive groups, as a calendar. -/
theorem Plan.calendar (p : Plan e q P T L H) (half : c+16 ≤ 32) (init : j.startBirth)
    (wide : Twenty.guarded j.r j.h e.x e.a true) :
    Thrust.Calendar e (fun r => P (c+r)) (fun r => T (c+r)) ∧ e.u+1002*Thrust.arc j.s ≤ P (c+0) ∧
      ∀ r, r+1 < 16 → T (c+r)+(1002*Thrust.arc j.s+40*j.s.high) < P (c+(r+1)) := by
  obtain ⟨sp,big,bl,co,rq,u⟩ := slot_sizes j
  refine gates_calendar (x:=fun r => opening j.s (c+r)) (y:=fun r => closing j.s (c+r))
    (fun r hr => ⟨p.pre _ (by omega),p.post _ (by omega)⟩) (fun r hr => ?_) (fun r hr => ?_) ?_ (fun r hr => ?_) init wide
  · obtain ⟨a,b,d⟩ := spaces j (show c+r < 32 by omega)
    unfold opening closing; omega
  · have h : (16*(c+(r+1))+1)*FiveEcho.spacing j.s = (16*(c+r)+16)*FiveEcho.spacing j.s+FiveEcho.spacing j.s := by ring
    unfold opening closing; omega
  · obtain ⟨a,b,d⟩ := spaces j (show c+0 < 32 by omega)
    unfold opening; omega
  obtain ⟨a,b,d⟩ := spaces j (show c+r < 32 by omega)
  unfold closing; omega

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
