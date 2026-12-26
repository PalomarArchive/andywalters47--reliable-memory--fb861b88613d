module

public import Race.Pace
public import Gacs.Paper.Time19.PressureWidth
public import Gacs.Paper.Time19.PressureReadAfter

/-! §§14.12, 14.16. While its arm is growing, a standing germ keeps its address, size,
stage and direction, and its age only goes up. So the newborn of a capture is still a
bidder with a paid run after the time of the next capture. -/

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
variable {s : Level} {p : Design} {δ : ℝ} {j : Stage p δ} {x y : ℤ} {a b t u v : Time}
  {r : Bool} {L : ℕ}

/-- What a growing germ does not change. -/
structure Same (x z : D s) : Prop where
  addr : z.core.val.addr = x.core.val.addr
  size : z.core.val.size = x.core.val.size
  start : z.core.val.stageStart = x.core.val.stageStart
  stop : z.core.val.stageEnd = x.core.val.stageEnd
  dir : z.dir = x.dir

theorem Same.refl (x : D s) : Same x x := ⟨rfl,rfl,rfl,rfl,rfl⟩
theorem Same.trans {x y z : D s} (h : Same x y) (k : Same y z) : Same x z :=
  ⟨k.addr.trans h.addr,k.size.trans h.size,k.start.trans h.start,k.stop.trans h.stop,k.dir.trans h.dir⟩

/-- The two dates which make a germ a growing one, with the count already made. -/
def running (x : D s) : Prop :=
  x.kind = .germ ∧ gGrowing x.core.val ∧ threshold x ≤ x.core.val.age.val + 1

theorem running.of_same {x z : D s} (h : running x) (e : Same x z) (on : z.kind = .germ)
    (old : x.core.val.age.val ≤ z.core.val.age.val)
    (room : z.core.val.age.val < x.core.val.stageEnd.val) : running z := by
  obtain ⟨_,grow,done⟩ := h
  refine ⟨on,⟨?_,?_⟩,?_⟩
  · rw [e.start,e.size]; exact grow.1.trans old
  · rw [e.stop]; exact room
  · unfold threshold at done ⊢
    rw [e.start,e.stop]; omega

/-- One call. -/
theorem running.step {i : Input (Control.S s)} {d : D s} (h : running i.center.2)
    (step : Follows i d) (on : d.kind = .germ) :
    Same i.center.2 d ∧ i.center.2.core.val.age.val ≤ d.core.val.age.val ∧
      d.core.val.age.val ≤ i.center.2.core.val.age.val + 1 := by
  obtain ⟨old,grow,done⟩ := h
  have alive : i.center.2.kind.live := by simp [old,Kind.live]
  have live : d.kind.live := by simp [on,Kind.live]
  have keep : change i = proceed i d.death := by
    rcases (step.survivor alive live).2 with e|⟨_,_,e⟩
    · exact e.2
    have new := step.kind.symm.trans on
    rw [e] at new
    exact (Kind.noConfusion new)
  obtain ⟨w,eq⟩ := step.on live.1
  have still : stageUpdate (cells i).center = (cells i).center :=
    ite_eq_right fun q => (ne_of_lt grow.2) q.2
  obtain ⟨_,age,size,_⟩ := readout step old on
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩
  · rw [eq,Control.put_core,keep]; rfl
  · rw [size]; exact keepSize done
  · rw [eq,Control.put_core,keep]
    change (stageUpdate (cells i).center).stageStart = _
    rw [still]; rfl
  · rw [eq,Control.put_core,keep]
    change (stageUpdate (cells i).center).stageEnd = _
    rw [still]; rfl
  · rw [updateDir step old on]
    exact ite_eq_right fun q => q.2 grow
  · rw [age]; exact advances old
  · rw [age]; exact advance old

/-- A growing germ which stands for the time of one capture, with 24 ages left in its stage. -/
theorem steadyRun (loc : LocalInput j.trial p.orbit j.n x j.w) (safe : inner p.plan j.n x y)
    (early : a ≤ b) (cap : b ≤ byFinish p.plan j.n + 3*j.s.high)
    (span : b ≤ a+(4+responseCalls:Time)*j.s.high)
    (stay : ∀ t ∈ Set.Icc a b, (j.data y t).kind = .germ)
    (first : running (j.data y a))
    (room : (j.data y a).core.val.age.val + 23 < (j.data y a).core.val.stageEnd.val) :
    Same (j.data y a) (j.data y b) ∧ running (j.data y b) ∧
      (j.data y a).core.val.age.val ≤ (j.data y b).core.val.age.val ∧
      (j.data y b).core.val.age.val ≤ (j.data y a).core.val.age.val + 23 := by
  let P (n : ℕ) (z : D j.s) := z.kind = .germ ∧ Same (j.data y a) z ∧ running z ∧
    (j.data y a).core.val.age.val ≤ z.core.val.age.val
  have charged : j.fundedAt y a b P := by
    apply Stage.pay_calls _ early _ ⟨stay a ⟨le_rfl,early⟩,.refl _,first,le_rfl⟩ (fun _ _ h =>
      h.1.trans_ne (by decide : Kind.germ ≠ .vac))
    · intro w newer prior _ u _ _ _ step n _ h
      have on := stay w ⟨newer.le,prior⟩
      obtain ⟨same,lo,_⟩ := h.2.2.1.step step on
      have all := h.2.1.trans same
      have older := h.2.2.2.trans lo
      have hi := slow loc safe newer.le (prior.trans cap)
        (fun q hq => stay q ⟨hq.1,hq.2.trans prior⟩) (prior.trans span)
      exact ⟨on,all,first.of_same all on older (by omega),older⟩
    exact fun _ _ prior => dayGuard loc safe (prior.trans cap)
  obtain ⟨_,_,h,_⟩ := charged
  exact ⟨h.2.1,h.2.2.1,h.2.2.2,slow loc safe early cap stay span⟩

end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.running.step
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.steadyRun
