module

public import Gacs.Paper.Frontier.CradleMeterGoal

/-! §13.3. A potential for inert or moving nonmembers, including an initially arbitrary March phase. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Splice
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {s : Level} {S D : Type} {A : Scene s S D}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ} {j : Bool}

open Control

/-- The ordinary March branch is forced. In particular neither a
terminal age reset nor the frozen-member correction can be used. -/
theorem debit {i : Ten.Input (Control.S s)} {d : Control.D s} (call : Follows i d)
    (live : i.center.2.kind.live) (active : d.kind.live)
    (old : i.center.2.kind ≠ .member) (last : d.kind ≠ .member) :
    let x := i.center.2
    x.repair.age.val ≤ d.repair.age.val ∧
    132*d.repair.age.val + x.marchWait.val ≤
      132*x.repair.age.val + d.marchWait.val + 1 := by
  dsimp only
  obtain ⟨no,eq⟩ := (call.survivor live active).2.resolve_right (by
    rintro ⟨_,_,c⟩
    apply last
    rw [call.kind,c]
    rfl)
  have age : d.repair.age = (march (cells i) i.center.2.marchWait).1.age := by
    have a := congrArg Head.age (call.head active.1)
    rw [eq] at a
    rw [a]
    change ageOut i = _
    unfold ageOut
    rw [ite_eq_right (fun k => old k.1),movement,marchStep_eq]
    rfl
  have spent := Stage.timer_spent call live active
  by_cases idle : (march (cells i) i.center.2.marchWait).1 = (cells i).center
  · rw [idle] at age
    change d.repair.age = i.center.2.repair.age at age
    rw [age]
    omega
  obtain ⟨one,can⟩ := (Thirteen.moves ..).mp idle
  have inc := (plus_age can.2.1).1
  have after : d.repair.age.val = i.center.2.repair.age.val+1 := by
    rw [age,march,ite_eq_left (show (waitStep true i.center.2.marchWait).1 = true ∧ mayMarch (cells i)
      from ⟨(fires _).mpr one,can⟩)]
    exact inc
  have reset : d.marchWait = loaded p₁ := by
    have stay : Control.continuing i (change i) := ⟨live,call.kind ▸ active⟩
    obtain ⟨w,rfl⟩ := call.on active.1
    rw [put_march]
    change (if Control.continuing i (change i) then
      if ending i then loaded p₁ else marchClock i else startMarch (change i).kind) = _
    rw [ite_eq_left stay,ite_eq_right no]
    exact march_fires i one can
  rw [reset]
  have p : (loaded p₁).val = 132 := rfl
  omega

end
end Gacs.Paper.Frontier.Cradle.Splice
