module

public import Passage22.Lift

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)

set_option maxHeartbeats 1800000
set_option maxRecDepth 4300
open Control
open scoped Control
theorem lift_tick {o : ℤ} {w : Time}
    (act : Control.Follows (j.inputAt x u) (j.data x v))
    (cold : (headAt j.r j.h ⟨x,u⟩).frozen.val = 0)
    (mem : (headAt j.r j.h ⟨x,u⟩).kind = .member)
    (top : (headAt j.r j.h ⟨x,u⟩).age.val = j.s.U-1)
    (zero : (headAt j.r j.h ⟨x,v⟩).age.val = 0)
    (now : j.liftOK o a ⟨x,v⟩ (k+1))
    (same : j.h x u = j.h x w) (wu : w ≤ u)
    (lag : u+j.s.low/4 ≤ v) (near : v ≤ w+j.s.high)
    (res : resident j.r j.h o ⟨x,w⟩)
    (old : j.liftOK o a ⟨x,w⟩ k →
       j.liftPrice t ⟨x,w⟩ k (j.calls x w)) :
    j.liftPrice t ⟨x,v⟩ (k+1) (j.calls x v) := by
  let i := j.inputAt x u
  have live : i.center.2.kind.live := by
    change (headAt j.r j.h ⟨x,u⟩).kind.live
    rw [mem];trivial
  have good : (j.data x v).kind.live := now.1.1
  have turn : ending i := by
    rcases (act.survivor live good).2 with ⟨_,eq⟩|⟨finish,_⟩
    · have out := act.head good.1
      rw [eq] at out
      have changeAge : (headAt j.r j.h ⟨x,v⟩).age = Control.ageOut i := congrArg Head.age out
      have pin : (cells i).center.frozen.val = 0 := cold
      have final : (cells i).center.age.val = j.s.U-1 := top
      rw [changeAge,Control.ageOut,ite_eq_right (fun q => q.2 pin),
        Control.movement,Control.marchStep] at zero
      simp only [ite_eq_right (show ¬((waitStep true i.center.2.marchWait).1 = true ∧
          mayMarch (cells i)) from fun h => h.2.2.1.ne final)] at zero
      change (cells i).center.age.val = 0 at zero
      have huge : 4*j.s.Q ≤ j.s.U := le_add_self
      have := (stages j.s).1
      omega
    exact finish
  have count : (j.data x v).marchWait = loaded p₁ := by
    have stay : Control.continuing i (change i) := ⟨live,act.kind ▸ good⟩
    generalize (j.data x v) = z at act good ⊢
    obtain ⟨_,rfl⟩ := act.on good.1
    rw [put_march]
    change (if Control.continuing i (change i) then (if ending i then loaded _ else marchClock i)
      else startMarch (change i).kind) = _
    rw [ite_eq_left stay,ite_eq_left turn]
  have tick : j.calls x v = 132 := by unfold calls;rw [count];rfl
  have prior : 1 ≤ j.calls x w := (march_range _).1
  have xw := res.2.2
  have xv := now.1.2.2
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have address : (headAt j.r j.h ⟨x,w⟩).addr.val = (headAt j.r j.h ⟨x,v⟩).addr.val :=
    mul_right_cancel₀ pos.ne' (add_left_cancel (xw.symm.trans xv))
  have dist : radius j.r j.h ⟨x,w⟩ = radius j.r j.h ⟨x,v⟩ := by unfold radius;rw [address]
  have hd := (j.data_eq same k).1
  have move : age j.r j.h ⟨x,w⟩ k + 1 = age j.r j.h ⟨x,v⟩ (k+1) := by
    unfold age
    rw [←hd,top,zero,Nat.succ_mul]
    change j.s.U-1+k*j.s.U+1 = 0+(k*j.s.U+j.s.U)
    have hu : 4*j.s.Q ≤ j.s.U := le_add_self
    have := (stages j.s).1
    omega
  have paid := old ⟨res,.inr (by rw [←hd];exact mem),
    now.2.2.move ((add_le_add_left wu _).trans lag) move.ge⟩
  have cap := cutCalls_cap (headAt j.r j.h ⟨x,v⟩) tick.le (by decide)
  apply j.lift_change paid near
  omega
end Stage
end
end Gacs.Paper.Frontier
