module

public import Gacs.Paper.Frontier.DuetAcrossStep

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Gap15
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1500000
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k n l : ℕ} {a b c t v u : Time}

/-- Extend the surviving strip by a quarter of a minimum dwell.
Every bond uses the same two-pitch gluing argument as in §17.2. -/
theorem Carriage.widenTime (cs : Caller.Clip j x a b c l)
    (span : c ≤ splitEnd j.s b) (start : c ≤ v)
    (paid : byTime j.s c v 108) (z : inside j.s i (m+1))
    (old : j.Carriage x a b i (m+1) v) (clean : j.cleanStrip x i (m+1) a t)
    (vt : v < t) (cost : t ≤ v+j.M.P.lower/4) :
    j.Carriage x a b i m t := by
  have later (k) (near : around i m k) (w) (vw : v < w) (wt : w ≤ t) :=
    Carriage.step cs span start paid z near old (clean.sub le_rfl le_rfl wt) vw (wt.trans cost)
  refine ⟨?_,?_⟩
  swap
  · intro w d k near
    rcases le_or_gt w v with past|now
    · exact old.hold w ⟨d.1,past⟩ k (near.weaken (Nat.le_succ _))
    exact (later _ near _ now d.2).2
  have life (k) (h : around i m k) (w) (d : w ∈ Set.Icc a t) :
      member j.A (Nineteen.place j.s x k) w := by
    rcases le_or_gt w v with past|now
    · exact (old.line _ ⟨d.1,past⟩).life _ (h.weaken (Nat.le_succ _))
    exact (later _ h _ now d.2).1
  have at' := cs.before.trans (cs.first.trans (start.trans vt.le))
  have run (k : ℕ) (h : around i m k) : MemberRun j.A (Nineteen.place j.s x k) a t :=
    ⟨j.ground,at',fun w l => life k h w l,clean k (h.weaken (Nat.le_succ _))⟩
  intro w date
  have bond (k : ℕ) (l : around i m k) (r : around i m (k+1)) :
      siblings (stateRow j.r j.h x w k) (stateRow j.r j.h x w (k+1)) true := by
    let P := fun c : Config ℤ j.L.S => siblings
      (j.A.F (c (Nineteen.place j.s x k))).toCell
      (j.A.F (c (Nineteen.place j.s x (k+1)))).toCell true
    refine row_induction (g:=j.h) (grid p.qread j.w j.n) P ?_ date
    intro u h prev
    rcases le_or_gt u v with ub|ub
    · exact (old.line _ ⟨h.1,ub⟩).edge k (l.weaken (Nat.le_succ _)) (r.weaken (Nat.le_succ _))
    have link := j.glue_at (r:=true) cs.start.fund ((run _ l).during le_rfl h.1 h.2)
      (by rw [(j.pitch_next x k).1];exact (run _ r).during le_rfl h.1 h.2)
      (cs.warm.trans ((cs.first.trans start).trans ub.le)) (fun v s => by rw [(j.pitch_next x k).1];exact prev _ s)
    rw [(j.pitch_next x k).1] at link
    exact link
  exact ⟨fun k h => life k h w date,bond⟩

theorem Carriage.shrink (old : j.Carriage x a b i m t) (h : n ≤ m) :
    j.Carriage x a b i n t :=
  ⟨fun _ d => ⟨fun k l => (old.line _ d).life k (l.weaken h),
      fun k l r => (old.line _ d).edge k (l.weaken h) (r.weaken h)⟩,
    fun w d k l => old.hold w d k (l.weaken h)⟩

end
end Gacs.Paper.Frontier.Stage

