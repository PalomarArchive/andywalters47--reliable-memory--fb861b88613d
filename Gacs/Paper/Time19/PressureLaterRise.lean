module

public import Gacs.Paper.Time19.PressureNextRise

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
variable {g : Goal} {e : Round g}
variable {c : ℤ} {i k : Address e.j.s} {b q t u : Time} {r : Bool}

def opened {s : Level} (A n : ℕ) (d : D s) :=
  d.kind = .germ ∧ A ≤ d.core.val.age.val ∧ (A = d.core.val.age.val →
    1 ≤ d.marchWait.val ∧ d.marchWait.val ≤ 131 ∧ (0 < n → d.marchWait.val ≤ 130))

theorem opened.step {s : Level} {v : Input (Control.S s)} {d : D s} {A n : ℕ}
    (h : opened A n v.center.2) (read : Follows v d) (live : d.kind = .germ)
    (young : v.center.2.core.val.age.val < s.U-2) :
    opened A (n+1) d := by
  have forward := advances (i:=v) h.1
  rw [←(readout read h.1 live).2.1] at forward
  refine ⟨live,h.2.1.trans forward,fun same => ?_⟩
  have prev := h.2.1
  obtain ⟨lo,hi,-⟩ := h.2.2 (by omega)
  obtain ⟨age,count⟩ := marchData read h.1 live
  rw [marchRegular (i:=v) h.1 (.inl young)] at count
  have stale : (march (cells v) v.center.2.marchWait).1.age = (cells v).center.age :=
    age.symm.trans (show d.core.val.age = v.center.2.core.val.age from Fin.ext (by omega))
  by_cases early : v.center.2.marchWait.val ≤ 129
  · rw [count]
    obtain ⟨a,b⟩ := coolWait _ _ lo early stale
    exact ⟨a,by omega,fun _ => by omega⟩
  have dec : d.marchWait.val = v.center.2.marchWait.val - 1 := by
    have no : ¬(0 < v.center.2.marchWait.val ∧ v.center.2.marchWait.val ≤ Seventeen.pause ∧
        ¬mayMarch (cells v)) := fun h => early (h.2.1.trans (by decide))
    rw [count,Seventeen.resumed,ite_eq_right no]
    change (waitStep true _).2.val = _
    simp [waitStep,show v.center.2.marchWait.val ≠ 0 by omega,show v.center.2.marchWait.val ≠ 1 by omega]
  omega

theorem laterRise : LaterRise := by
  intro seed g e c b ok k a rise prior next
  let A := datedAge e c k a
  have atA : opened A 0 (col e.j c k.val a) :=
    ⟨rise.live.on,le_refl _,fun _ => by rw [rise.count];decide⟩
  have space := (ok.clear k a prior.le rise.live).1
  have cost : e.j.fundedAt (body e.j c k.val) a b (opened A) := by
    apply Stage.pay_calls _ prior.le _ atA (fun _ _ h =>
      h.1.trans_ne (by decide : Kind.germ ≠ .vac))
    · intro v newer before _ q _ _ _ act n _ h
      exact h.step act (ok.clear.stay seed ok.cap rise.live newer.le before).on
        (earlyClock seed space ((le_trans ‹q < v›.le before).trans ok.cap) h.1)
    exact fun _ _ h => dayGuard e.waiting.1 space.inside
      (((h.trans ok.cap).trans e.time).trans le_self_add)
  obtain ⟨n,_,h,absent⟩ := cost
  have pos : 0 < n := Nat.pos_of_ne_zero fun z => absent z _ prior le_rfl next.changed
  have advanced : datedAge e c k a < datedAge e c k b := by
    refine lt_of_le_of_ne h.2.1 (fun equal => ?_)
    have tooSmall : (col e.j c k.val b).marchWait.val ≤ 130 := (h.2.2 equal).2.2 pos
    rw [next.count] at tooSmall
    exact (by decide : ¬p₁-1 ≤ 130) tooSmall
  by_contra! early
  obtain ⟨f,rules⟩ := ok.rules
  have x : phaseTag e c k a = Stamp.series e.j.s.plan.R f (datedAge e c k a) :=
    rules a prior.le k rise.live
  have y : phaseTag e c k b = Stamp.series e.j.s.plan.R f (datedAge e c k b) :=
    rules b le_rfl k next.live
  rw [x] at early
  have same := (Stamp.interval advanced.le early).1
  rw [←x,←y,next.atAge,rise.atAge] at same
  exact advanced.ne same.symm

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
