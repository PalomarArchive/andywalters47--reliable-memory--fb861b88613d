module

public import Gacs.Paper.Time19.PressureTapCool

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

theorem tap.cool (h : tap e c i q) (seed : Seeded) (cap : q ≤ e.stop)
    (clear : steady e c q) (live : stands e c i t)
    (act : Follows (atCol e.j c i.val q) (col e.j c i.val t)) :
    cooling (datedAge e c i q) (col e.j c i.val q).core.val.stageEnd.val (col e.j c i.val t) := by
  let v := atCol e.j c i.val q
  have same : stageUpdate v.center.2.core.val = v.center.2.core.val := by
    apply ite_eq_right
    intro h'
    have age := h'.2
    have strong := (h.1.valid seed cap clear).1
    change (col e.j c i.val q).core.val.age.val = (col e.j c i.val q).core.val.stageEnd.val at age
    rw [h.2.1] at age
    have R : 400000000 ≤ e.j.s.plan.R := huge g
    change (col e.j c i.val q).core.val.stageStart.val + e.j.s.plan.R ≤
      (col e.j c i.val q).core.val.stageEnd.val at strong
    omega
  obtain ⟨_,first,last⟩ := captured act h.1.on live.on
  rw [same] at first last
  have lo := advances (i:=v) h.1.on
  rw [←(readout act h.1.on live.on).2.1] at lo
  refine ⟨live.on,fun _ => ⟨congrArg Fin.val (first.trans h.2.1.symm),
    congrArg Fin.val last,lo,?_⟩⟩
  intro here
  obtain ⟨m,w⟩ := marchData act h.1.on live.on
  have val : v.center.2.marchWait.val = 129 := h.2.2
  rw [w,marchRegular (i:=v) h.1.on (.inr (by rw [val];decide))]
  exact coolWait _ _ (by rw [val];decide) val.le (m.symm.trans (Fin.ext here))

theorem coolThrough {a z : ℕ} (seed : Seeded) (cap : b ≤ e.stop)
    (clear : steady e c b) (st : stands e c i t) (early : t ≤ b)
    (start : cooling a z (col e.j c i.val t)) : cooling a z (col e.j c i.val b) := by
  let y := body e.j c i.val
  have space := (clear i t early st).1
  have held : e.j.fundedAt y t b (fun _ => cooling a z) := by
    apply Stage.pay_calls _ early _ start
      (fun _ _ h => h.1.trans_ne (by decide : Kind.germ ≠ .vac))
    · intro v lo hi _ w _ _ _ read n _ prior
      exact prior.step read (clear.stay seed cap st lo.le hi).on
        (earlyClock seed space ((le_trans ‹w < v›.le hi).trans cap) prior.1)
    exact fun _ _ hi => dayGuard e.waiting.1 space.inside
      (((hi.trans cap).trans e.time).trans le_self_add)
  obtain ⟨_,_,h,_⟩ := held
  exact h

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
