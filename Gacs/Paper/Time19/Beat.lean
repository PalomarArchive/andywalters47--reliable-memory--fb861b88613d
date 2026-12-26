module

public import Gacs.Paper.Time19.Crossing

/-! The actual old March invocation at every late address-zero switch. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.Pending WorkBand
open scoped Classical Control
noncomputable section

variable {D : Design} {δ : ℝ} {j : Stage D δ} {o : ℤ} {lo hi t v w q : Time} {pivot : ℕ}

def level (j : Stage D δ) (o : ℤ) (t : Time) := Ballot.ageAt j o t
def left (j : Stage D δ) (o : ℤ) (t : Time) := (j.data o t).marchWait.val
def seenAt (j : Stage D δ) (o : ℤ) (t : Time) := Control.cells (j.inputAt o t)

structure Beat (j : Stage D δ) (o : ℤ) (w q v : Time) : Prop where
  stamp : switch j.h o w
  next : Seven.nextSwitch j.h o w v
  low : w + j.s.low ≤ v
  high : v ≤ w + j.s.high
  earlier : w < q
  later : q < v
  old : j.h o q = j.h o w
  age : (shoulderMarch (seenAt j o q) (j.data o w).marchWait).1.age.val = level j o v
  count : (shoulderMarch (seenAt j o q) (j.data o w).marchWait).2 = (j.data o v).marchWait

theorem rootLoc (j : Stage D δ) (o : ℤ) : Nineteen.place j.s o 0 = o := by simp [Nineteen.place]

theorem atRoot (j : Stage D δ) (o : ℤ) (t : Time) : heightAt j o 0 t = level j o t := by
  rw [heightAt,zeroPoint]
  rfl

theorem atRootCell (b : Stretch j o lo hi pivot) (dt : t ∈ Set.Icc lo hi) :
    (j.data o t).kind = .member ∧ (j.data o t).core.val.addr.val = 0 := by
  have h := b.identified (by have := (stages j.s).1;omega : 0 < j.s.Q) dt
  rw [zeroPoint] at h
  exact ⟨h.1,h.2⟩

theorem rootExists (b : Stretch j o lo hi pivot) (dt : t ∈ Set.Icc lo hi) :
    j.L.L.present (j.h o t) := by
  have h := (b.run (by have := (stages j.s).1;omega : 0 < j.s.Q)).run.occupied t dt.1 dt.2
  rw [zeroPoint] at h
  exact h

theorem rootRim (b : Stretch j o lo hi pivot) (dt : t ∈ Set.Icc lo hi) :
    resident j.r j.h o ⟨o,t⟩ ∧ j.rim o o := by
  have on : 0 < j.s.Q := by have := (stages j.s).1;omega
  have a := j.row_resident (b.strip.rows _ dt) on
  have c := j.rim_self (o:=o) on
  rw [rootLoc] at a c
  exact ⟨a,c⟩

theorem beat (b : Stretch j o lo hi pivot) (late : lo+2818*j.s.high < v) (dv : v ≤ hi)
    (jump : switch j.h o v) :
    ∃ w q, Beat j o w q v := by
  have lv : lo ≤ v := le_self_add.trans late.le
  have deep : ¬j.fresh lo v := by
    exact (lt_of_le_of_lt (add_le_add_right
      (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _) late).not_ge
  obtain ⟨w,stamp,next,_⟩ := Thirteen.prior j.ground.regular.finite (zero_le.trans_lt late) jump
  obtain ⟨now,rim⟩ := rootRim b ⟨lv,dv⟩
  obtain ⟨here,lag,_⟩ := j.rim_prior b.strip.dry rim deep dv now next
  have guard := (j.rim_view b.strip.dry rim deep dv v le_rfl
    (lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered))).2
  have toll := Fourteen.lower j.ground.tests stamp next here (own_guard _ guard)
  obtain ⟨q,wq,time,_,eq,act⟩ := Fourteen.observation j.ground.tests j.ground.regular.right
    j.ground.regular.finite stamp next here guard
  have early : q < v := (lt_add_of_pos_right _ (by
    have := j.M.P.pos; positivity : 0 < j.M.P.lower/4)).trans_le time
  have warm : lo+2817*j.s.high < q := by
    have h : lo+2817*j.s.high+j.s.high < w+j.s.high :=
      (show lo+2817*j.s.high+j.s.high = lo+2818*j.s.high by ring).trans_lt (late.trans_le lag)
    exact (lt_of_add_lt_add_right h).trans wq
  have dq : q ∈ Set.Icc lo hi := ⟨le_self_add.trans warm.le,early.le.trans dv⟩
  have prior := (rootRim b dq).1
  have thaw := j.thawed_rim b.strip.dry b.strip.safe (fun _ l => (b.strip.rows _ l).cohort)
    warm dq.2 rim prior
  have high := Ballot.notCut b.strip (by have := (stages j.s).1;omega : 0 < j.s.Q) b.time q dq
  rw [rootLoc] at high
  obtain ⟨_,_,a,c⟩ := open_motion (j.physical _ _ _ act) prior.1 now.1 thaw high
  change j.h o q = j.h o w at eq
  have cnt : (j.data o q).marchWait = (j.data o w).marchWait :=
    congrArg (fun z => (j.cell z).2.marchWait) eq
  refine ⟨w,q,stamp,next,toll,lag,wq,early,eq,?_,?_⟩
  · rw [←cnt]
    exact congrArg Fin.val a
  rw [←cnt]
  exact c (by change (j.data o v).kind ≠ .germ;rw [(atRootCell b ⟨lv,dv⟩).1];decide)
    (.inr (atRootCell b dq).1)

end
end Gacs.Paper.Frontier.Time19
