module

public import Alternating23.Middle
public import Sunrise23.Owner

@[expose] public section

/- #6747. Date23.report. Pay soon on the real clear strip by
charging the remaining time after the actual sample. -/
namespace Gacs.Paper.Frontier.Cradle.Glass.Suffix23
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.Ballot Stage.Pending WorkBand WorkBand.Cycle WorkBand.Cycle.MailTime
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4500
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {e : j.Task} {hi t : Time}

/-- Use the actual relight proof. No Frontier instance or field is
required for the clock, even though an old wrapper takes one. -/
theorem paidClock (init : j.startBirth) : Twenty.Clock j.r j.h j.c j.M := by
  have work : j.restoredOnDemand :=
    GTargets.fromService (GTargets.serviceOfCensus GTargets.relight_bound.clock) g j init
  constructor
  · intro x a u v w k _
    let r : j.Closed := Stage.Closed.fromPair j x a u v w k
    have room : 400000000 ≤ j.s.plan.R :=
      le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)
    exact r.from_service room (j.guarded_handover (Assembly.receiver.room g) init) work
  · intro x y a u v w k l
    let r : j.Pending := ⟨x,y,a,u,v,w,k,l⟩
    have narrow := WorkBand.filtered r (Stage.paid (Assembly.receiver.room g) j) (Assembly.receiver.room g)
    by_cases wait : WorkBand.waiting r
    · exact Thrust.wait_closed init r (WorkBand.earned g j r wait)
    have done : ¬r.traceWork := fun h => wait (narrow h)
    exact r.restoredBound (Stage.paid (Assembly.receiver.room g) j) (Assembly.receiver.room g) init work
      (fun h => (done h).elim) (fun h => (done h).elim)
      (fun h => (done h).elim) (fun h => (done h).elim)

theorem upper (init : j.startBirth)
    (wide : Twenty.guarded j.r j.h e.x e.a true) : e.v ≤ e.u+j.s.next.high := by
  have l : e.a ≤ e.u := by
    have call := e.event.1
    split at call
    · rename_i h
      exact h.1.le.trans call.ge
    exact call.1.le
  have terminal : e.v ≤ e.a+2*j.s.next.high := e.event.2.2.2
  have h : 0 < j.s.next.high := (limits j.s.next).2.2.1.trans_le (limits j.s.next).2.2.2.1
  have active (u : Time) (a : e.a ≤ u) (b : u ≤ e.v) : Ten.active j.s.next.high e.a u :=
    ⟨lt_of_le_of_lt a (lt_add_of_pos_right _ (by positivity : 0 < 2*j.s.next.high)),
      b.trans (terminal.trans (add_le_add_right
        (mul_le_mul_of_nonneg_right (show (2:Time) ≤ 3 by norm_num) zero_le) _))⟩
  have bound := Twenty.maximum j.r j.h j.c j.M j.gridline (paidClock init)
    e.x e.a wide e.x (by simp)
  by_contra! later
  refine bound ⟨e.u,e.u+j.s.next.high,l,active _ l e.event.2.2.1.1.le,
    active _ (l.trans le_self_add) later.le,e.event.2.1,le_rfl,?_⟩
  rintro ⟨t,later',last,hit⟩
  exact (last.trans_lt later).not_ge (e.event.2.2.1.2.2 t later' hit)

theorem charge {x : ℤ} (room : 400000000 ≤ j.s.plan.R)
    (run : MemberRun j.A x t hi)
    (free : ∀ w ∈ Set.Ico t hi, (j.A.F (j.h x w)).frozen.val = 0)
    (endAt : switch j.h x hi)
    (low : 32*(j.A.F (j.h x t)).age.val ≤ j.s.U)
    (high : j.s.U ≤ (j.A.F (j.h x hi)).age.val + j.s.Q) :
    20*t + 19*j.s.next.low ≤ 20*hi := by
  obtain ⟨ps,q⟩ := Stage.to_switch run free endAt
  obtain ⟨zero,amount⟩ := Stage.Tick.total q
  change ((j.A.F (j.h x hi)).age.val:ℤ)-(j.A.F (j.h x t)).age.val ≤ _ at amount
  have d := Fifteen.partial_cost j.A j.c.wait q
  rw [zero] at d
  have b := (period_factors j.s.plan.large j.s.n).1
  rw [Twelve.elapsed] at b
  change _ + j.s.plan.R*j.s.Q = _ at b
  have huge := Nat.mul_le_mul_right j.s.Q room
  have size := (stages j.s).1
  have pro : 19*loFactor j.s.plan.R j.s.n ≤ 20*(ps.length-(delta+1)) := by
    norm_num [p₁,p₀,delta] at b d ⊢
    omega
  have cost : TraceBudget j.A ⟨x,t⟩ ps ⟨x,hi⟩ :=
    ⟨Fifteen.weaken q (fun _ _ k => .inl (.inl k.upright)),(Stage.Tick.count q).1.trans (by omega)⟩
  have elapsed := Fifteen.full_time _ cost (Fifteen.weaken q (fun _ _ k => k.dwell))
    (Fifteen.weaken q (fun _ _ k => k.no_transfer))
  change t + ((ps.length-(delta+1):ℕ):Time)*j.s.low ≤ hi at elapsed
  have bnd : 19*j.s.next.low ≤ 20*((ps.length-(delta+1):ℕ):Time)*j.s.low := by
    change 19*(↑(Eleven.lower j.s.plan.R (j.s.n+1)):Time) ≤ _
    rw [Eleven.lower,mul_comm (Eleven.lower j.s.plan.R j.s.n), Nat.cast_mul,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast pro) zero_le
  rw [mul_assoc] at bnd
  exact (add_le_add le_rfl bnd).trans ((mul_add _ _ _).ge.trans
    (mul_le_mul_of_nonneg_left elapsed zero_le))

theorem prefixSoon (init : j.startBirth) (cold : e.clearWork)
    (wide : Twenty.guarded j.r j.h e.x e.a true)
    (span : Sunrise23.early e hi)
    (warm : EarlyStrip.margin j (seedAt j.s e.u) ≤ t) (inside : t ≤ hi)
    (young : 32*heightAt j e.x (j.s.Q/2) t ≤ j.s.U) : soon g j e t := by
  let x := Nineteen.place j.s e.x (j.s.Q/2)
  let a := seedAt j.s e.u
  have H := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have start : a+2*j.s.high = e.u := seed_date (fundedStart j e (Assembly.receiver.room g) init cold)
  have later : e.u < t := by
    rw [← start]
    exact lt_of_lt_of_le (add_lt_add_right (mul_lt_mul_of_pos_right
      (by norm_num : (2:Time) < 2820) H) _) warm
  have body := span.1.strip
  have on := Nat.lt_of_succ_lt body.inside.2
  have lo : a ≤ t := le_self_add.trans warm
  have life : MemberRun j.A x t hi := (span.1.run on).during lo inside le_rfl
  change 32*(j.A.F (j.h x t)).age.val ≤ j.s.U at young
  have old : j.s.U ≤ (j.A.F (j.h x hi)).age.val+j.s.Q :=
    le_of_not_gt (show ¬j.belowAt e.x (j.s.Q/2) hi from span.1.late)
  have large : 4*j.s.Q ≤ j.s.U := le_add_self
  have size := (stages j.s).1
  have fresh : (j.A.F (j.h x t)).age.val+j.s.Q < j.s.U := by omega
  obtain ⟨v,tv,vb,last,out,_⟩ := firstExit (P:=fun z => (j.A.F z).age.val+j.s.Q < j.s.U)
    (x:=x) j.ground.regular.right j.ground.regular.finite inside fresh (not_lt.mpr old)
  have exactDate := le_antisymm vb (le_of_not_gt fun h =>
    out (body.low _ ⟨lo.trans tv.le,h⟩))
  subst v
  have free (w : Time) (pos : w ∈ Set.Ico t hi) : (j.A.F (j.h x w)).frozen.val = 0 :=
    j.thawed_rim body.dry body.safe (fun _ h => (body.rows _ h).cohort)
      (lt_of_lt_of_le (add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num) H) _)
        (warm.trans pos.1))
      pos.2.le (j.rim_self on)
      (j.row_resident (body.rows _ ⟨lo.trans pos.1,pos.2.le⟩) on)
  have left := charge span.1.room life free last young old
  have right := span.2.2.2.trans (upper init wide)
  have ratio : 1000000*j.s.next.high ≤ 1000071*j.s.next.low := by
    unfold Level.high Level.low
    exact_mod_cast (Layout.tight j.s.plan (j.s.n+1))
  refine ⟨later,?_⟩
  rify at left right ratio ⊢
  linarith only [left,right,ratio,NNReal.coe_nonneg j.s.next.low]

#print axioms prefixSoon
#print axioms paidClock
#print axioms upper
#print axioms charge
end
end Gacs.Paper.Frontier.Cradle.Glass.Suffix23
