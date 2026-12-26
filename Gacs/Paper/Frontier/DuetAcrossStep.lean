module

public import Gacs.Paper.Frontier.DuetAcrossPorts

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Gap15
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1500000
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k n l : ℕ} {a b c t v u : Time}

/-- A queued read may predate the decision. In this case only the
caller's own end flag is needed, since a late cell keeps its flag. -/
theorem Carriage.step (cs : Caller.Clip j x a b c l)
    (span : c ≤ splitEnd j.s b) (start : c ≤ v)
    (paid : byTime j.s c v 108) (z : inside j.s i (m+1)) (on : around i m k)
    (old : j.Carriage x a b i (m+1) v) (clean : j.cleanStrip x i (m+1) a t)
    (vt : v < t) (cost : t ≤ v+j.M.P.lower/4) :
    member j.A (Nineteen.place j.s x k) t ∧
      (stateRow j.r j.h x t k).doomed = false := by
  let y := Nineteen.place j.s x k
  let P := fun u => (j.A.F u).kind = .member ∧ (j.A.F u).doomed = false
  have h := on.weaken (Nat.le_succ _)
  have insideK := Nat.lt_of_succ_lt (around.inner z h).2
  have bv := cs.first.trans start
  have warm : a+j.M.P.upper ≤ v := le_trans
    (by rw [two_mul];exact add_le_add_right le_self_add _) (cs.warm.trans bv)
  have av := cs.before.trans bv
  have ready : P (j.h y v) :=
    ⟨(old.line v ⟨av,le_rfl⟩).life k h,old.hold v ⟨bv,le_rfl⟩ k h⟩
  change P (j.h y t)
  by_contra lost
  obtain ⟨q,vq,qt,flip,no,still⟩ := firstExit (x:=y) (P:=P)
    j.ground.regular.right j.ground.regular.finite vt.le ready lost
  obtain ⟨r,seen,step,_⟩ := Thirteen.prior j.ground.regular.finite (zero_le.trans_lt vq) flip
  have was : P (j.h y r) := by
    rcases le_total v r with vr|rv
    · exact still _ vr step.1
    change P (j.A.h y r)
    rw [←throughout j.ground.regular.right step rv vq]
    exact ready
  have active : (j.A.F (j.h y r)).kind.live := by rw [was.1];trivial
  obtain ⟨u,ru,lag,time,_,read⟩ := Fourteen.observation j.ground.tests j.ground.regular.right
    j.ground.regular.finite seen step (j.ground.letters _ active).1
      (clean k h q ⟨av.trans vq.le,qt⟩)
  have us : u ∈ Set.Icc a v :=
    ⟨(lt_of_add_lt_add_right ((warm.trans vq.le).trans_lt time)).le,
      le_of_add_le_add_right (lag.trans (qt.trans cost))⟩
  have same : stateRow j.r j.h x u k = stateRow j.r j.h x (max b u) k :=
    congrArg j.r.state ((throughout j.ground.regular.right step ru.le (us.2.trans_lt vq)).trans
      (throughout j.ground.regular.right step (ru.le.trans (le_max_right b u))
        ((max_le bv us.2).trans_lt vq)).symm)
  have stop : max b u ≤ v := max_le bv us.2
  have flag : (stateRow j.r j.h x u k).doomed = false := by
    rw [same]; exact old.hold _ ⟨le_max_left _ _,stop⟩ k h
  obtain ⟨ports,links⟩ := (old.line u us).ports z on (clean k h u ⟨us.1,us.2.trans vt.le⟩)
  apply no
  refine survives_cut (j.physical (atTime j.h u) y _ read) ((old.line _ us).life _ h)
    ports flag ?_ ?_
  · let act := j.inputAt y u
    change Control.keepDoom act = false
    rcases le_total u b with early|after
    · apply (Control.end_retained act _).trans flag
      change j.s.U-3*j.s.Q < (stateRow j.r j.h x u k).age.val
      rw [same,max_eq_left early]
      have := cs.old insideK
      have := (stages j.s).1
      have space : 4*j.s.Q ≤ j.s.U := le_add_self
      omega
    apply Control.same_neighbors act false flag
    intro side _
    obtain ⟨idx,good,equal⟩ := links side
    change (act.side side).2.core.val.doomed = false
    change act.side side = _ at equal
    rw [equal]
    exact old.hold _ ⟨after,us.2⟩ _ good
  change (stateRow j.r j.h x u k).age.val ≠ j.s.process
  rw [same]
  have run : MemberRun j.A y b (max b u) := ⟨j.ground,le_max_left _ _,
    fun w d => (old.line w ⟨cs.before.trans d.1,d.2.trans stop⟩).life k h,
    fun w d => clean k h w ⟨cs.before.trans d.1,d.2.trans (stop.trans vt.le)⟩⟩
  have band := edgePlus span (stop.trans paid) (cs.old insideK) run
  exact away_process j.s cs.room (z:=(stateRow j.r j.h x (max b u) k).age)
    (by unfold edgeAge at *;omega)

end
end Gacs.Paper.Frontier.Stage

