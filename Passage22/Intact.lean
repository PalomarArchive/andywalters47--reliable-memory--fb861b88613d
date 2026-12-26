module

public import Passage22.Motion

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 6000

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v d : Time} {x y z o : ℤ} {n k l m : ℕ} {i q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)
variable {w : Time}

theorem lift_intact (strip : j.Intact o d v) (late : EarlyStrip.margin j d < v)
    (stamp : switch j.h x w) (st : Seven.nextSwitch j.h x w v)
    (same : j.h x u = j.h x w) (wu : w ≤ u)
    (lag : u+j.s.low/4 ≤ v) (near : v ≤ w+j.s.high)
    (act : Control.Follows (j.inputAt x u) (j.data x v))
    (now : j.liftOK o a ⟨x,v⟩ k) (past : a < v) (awake : j.armStart o w)
    (old : ∀ l, j.liftOK o a ⟨x,w⟩ l → j.liftPrice t ⟨x,w⟩ l (j.calls x w))
    (read : ∀ y l, j.liftOK o a ⟨y,u⟩ l → j.liftPrice t ⟨y,u⟩ l 0) :
    j.liftPrice t ⟨x,v⟩ k (j.calls x v) := by
  have deep := EarlyStrip.deep late
  have age := EarlyStrip.old late near
  have begun : d ≤ w := le_self_add.trans age.le
  have start := begun.trans wu
  have last : u ≤ v := le_self_add.trans lag
  have row := strip.held u ⟨start,last⟩
  have carry (r : resident j.r j.h o ⟨x,w⟩)
      (l : calm (headAt j.r j.h ⟨x,w⟩)) :
      j.liftPrice t ⟨x,v⟩ k (j.calls x v) := by
    have cold := j.cohort_cold strip.dry strip.safe strip.held age st.1.le r
    have visible (mem : (headAt j.r j.h ⟨x,u⟩).kind = .member) : guard j.M j.h x u true := by
      have before : (headAt j.r j.h ⟨x,w⟩).kind = .member := by
        rw [←(j.data_eq same k).1]
        exact mem
      obtain ⟨i,on,rfl⟩ := j.in_pitch r before
      exact strip.safe i on u ⟨start,last⟩
    exact j.lift_rest act row visible cold now past same wu lag near r l awake old read
  by_cases m : (headAt j.r j.h ⟨x,v⟩).kind = .member
  · obtain ⟨i,on,rfl⟩ := j.in_pitch now.1 m
    have prior := strip.held w ⟨begun,st.1.le⟩
    exact carry (j.cohort_resident prior on) (.inr (prior.2 i on).2)
  rcases (j.arm_back strip.dry deep le_rfl now.1 m stamp st).2 with was|⟨off,_⟩
  · exact carry was.1 (.inl (was.2.2.trans_lt (now.2.1.resolve_right m)))
  have on := (j.late_prior strip.dry deep le_rfl now.1 st).1
  have sleep : (j.data x w).kind = .latent :=
    by_contradiction fun n => off ⟨(p.present j.n _).mp on,n⟩
  apply j.lift_birth now lag (near.trans (add_le_add_left wu _)) act _ m read
  unfold data
  rw [same]; exact sleep

theorem lift_read (now : j.liftOK o a ⟨x,v⟩ k)
    (eq : j.h x v = j.h x w) (wv : w ≤ v) (near : v ≤ w+j.s.high)
    (seen : j.liftOK o a ⟨x,w⟩ k → j.liftPrice t ⟨x,w⟩ k (j.calls x w)) :
    j.liftPrice t ⟨x,v⟩ k 0 := by
  obtain ⟨same,_,level,rad⟩ := j.data_eq eq k
  have before : j.liftOK o a ⟨x,w⟩ k := by
    refine ⟨?_,?_,now.2.2.prev wv level⟩
    · simpa only [resident,same] using now.1
    rw [← same]
    exact now.2.1
  have lo : 1 ≤ j.calls x w := (march_range _).1
  have := cutCalls_floor (headAt j.r j.h ⟨x,w⟩) (j.calls x w)
  apply j.lift_change (seen before) near
  rw [cutCalls_zero]
  omega

end Stage
end
end Gacs.Paper.Frontier
