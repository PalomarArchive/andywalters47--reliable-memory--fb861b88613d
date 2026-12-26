module

public import Gacs.Paper.Time19.PressureBlockedSib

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

theorem counterClear {s : Level} {v : Input (Control.S s)} {d : D s}
    (act : Follows v d) (live : d.kind = .germ)
    (past : v.center.2.kind = .germ ∨ v.center.2.kind = .latent) :
    0 < d.marchWait.val ∧ (d.marchWait.val ≤ Seventeen.pause → d.core.val.frozen.val = 0) := by
  have real : d.kind.live := by rw [live];decide
  obtain ⟨x,eq⟩ := act.on real.1
  have yes : (change v).kind = .germ := act.kind.symm.trans live
  rcases past with old|lat
  · refine ⟨?_,fun _ => ?_⟩
    · rw [(marchData act old live).2]
      have a : Seventeen.pause = 65 := rfl
      have c : p₁ = 132 := rfl
      have tick : 0 < (waitStep true v.center.2.marchWait).2.val := by
        simp only [waitStep,Bool.not_true,Bool.false_or,decide_eq_true_eq,loaded]
        split_ifs <;> simp only <;> omega
      rw [marchClock,ite_eq_right (germ_turn v old)]
      split_ifs
      · exact tick
      · rename_i hold
        unfold onHold at hold
        omega
      · exact tick
      rw [movement,marchStep]
      simp only
      split
      · exact (by decide : 0 < Seventeen.halfway.val)
      exact tick
    have on : v.center.2.kind.live := by rw [old];decide
    have notMem : v.center.2.kind ≠ .member := by rw [old];decide
    rw [eq,put_core]
    change (writeCore v _).val.frozen.val = 0
    simp [writeCore,on,notMem,Fourteen.blank]
  have inactive : ¬continuing v (change v) := by
    intro blocked
    exact blocked.1.2 lat
  have fresh : d.marchWait = loaded _ := by
    rw [eq]
    unfold put
    split <;> simp only [Control.assembled,ite_eq_right inactive,yes,startMarch,
      Fourteen.armSeed] <;> rfl
  rw [fresh]
  exact ⟨by decide,fun bad => False.elim ((by decide : ¬(loaded p₁).val ≤ Seventeen.pause) bad)⟩

theorem stands.reset (st : stands e c i t) (seed : Seeded) (ok : Ordered e c t) :
    0 < (col e.j c i.val t).marchWait.val ∧
      ((col e.j c i.val t).marchWait.val ≤ Seventeen.pause →
        (col e.j c i.val t).core.val.frozen.val = 0) := by
  obtain ⟨_,_,_,_,on,act,_⟩ := historyStep seed ok st
  exact counterClear act st.on (previousKind act on st.on)

theorem genuineJam : GenuineJam := by
  intro seed g e c t ok i st short failed
  by_contra free
  apply failed
  refine ⟨(st.reset seed ok).2 short,st.earlyAge seed ok,?_⟩
  intro j adj sib
  left
  obtain ⟨k,right,eq,same⟩ := visibleBrother seed ok st (r:=j) adj sib
  change siblings (col e.j c i.val t).core.val ((atCol e.j c i.val t).side j).2.core.val j at sib
  change siblings (plus (col e.j c i.val t).core.val) ((atCol e.j c i.val t).side j).2.core.val j
  rw [eq] at sib ⊢
  exact clearMove seed ok st right free same sib

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
