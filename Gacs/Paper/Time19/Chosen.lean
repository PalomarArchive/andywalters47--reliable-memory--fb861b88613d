module

public import Gacs.Paper.Time19.Patient

@[expose] public section

namespace Gacs.Paper.Frontier.Time19
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.Pending WorkBand
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
noncomputable section

variable {D : Design} {δ : ℝ} {j : Stage D δ} {o : ℤ}
  {lo hi t v w q r z a u : Time} {pivot : ℕ}

variable {p : Design} {i n : ℕ} {x : ℤ} {w : Sample p.base}

theorem waitSignal :
    hit n a (area p.plan n x) (waitTest p n x a) w i ↔
      dated p.plan n a i ∧ settle p.plan n a i ∧ trigger p n x a w i := by
  have h : Lift21.agrees (area p.plan n x) i (prefixAt (area p.plan n x) w i) w :=
    Lift21.agrees_extend _
  exact and_congr_right' (and_congr_right' ⟨triggerLater h,triggerLater h.flip⟩)

theorem patientChoice : PatientChoice := by
  intro g j e lo hi i birth live tr s
  let p := installed g
  have guard : SelfOrg.guarded p.orbit j.trial (j.n+1) e.x e.a j.w e.u e.v :=
    ⟨e.openAt,e.event,live⟩
  have safe : protectedReads j.r j.h := fun _ _ =>
    Nineteen.transparent j.r j.h j.gridline j.ground.regular
      (j.guarded_handover (Assembly.receiver.room g) birth)
  let date := i + delay p.plan j.n
  have found : hit j.n e.a (area p.plan j.n e.x) (waitTest p j.n e.x e.a) j.w date := by
    refine waitSignal.mpr ⟨s.date,tr.earned s,i,rfl,?_,e.u,(Twenty.first j.r j.h e.event).1,
      s.paid,woke safe guard⟩
    exact (gateOn (p:=p) (n:=j.n) (w:=j.w) (x:=e.x)
      (s.present i s.lower le_rfl)).mpr s.on
  obtain ⟨k,got,atK,first⟩ := actualHit j.n e.a (area p.plan j.n e.x)
    (waitTest p j.n e.x e.a) j.w ⟨_,found⟩
  have best : k = date := by
    refine le_antisymm (first _ found) ?_
    obtain ⟨_,paid,l,rfl,y,t,early,due,z⟩ := waitSignal.mp got
    have act := pastEntry safe guard early z
    rw [Nat.cast_add] at due
    have before : e.u ≤ l := act.trans (le_of_add_le_add_right
      (due.trans (add_le_add_right (delayPaid p.plan j.n) _)))
    have low := tr.start before paid
    by_contra! h
    have small : l < i := by unfold date at h; omega
    exact s.first l low small ((gateOn (p:=p) (n:=j.n) (w:=j.w) (x:=e.x)
      (s.present l low small.le)).mp y)
  exact atK.trans (congrArg Nat.cast best)

end
end Gacs.Paper.Frontier.Time19
