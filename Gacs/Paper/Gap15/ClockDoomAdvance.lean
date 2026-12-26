module

public import Gacs.Paper.Gap15.ClockDoomCrest

/-! G · §16.4 → §20.2. Until its last age a cold protected doomed member cannot die or go backwards. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}

open Fifteen Gap15
namespace Doom

open Seventeen.Locus
variable {j}


def ripe (x : Cell s) := late x ∧ x.doomed = true

open Control
theorem advance {i : Ten.Input (Control.S s)} {z : Control.D s}
    (f : Control.Follows i z) (m : i.center.2.kind = .member) (links : cutPorts i)
    (quiet : ¬Control.cleared i)
    (old : ripe (cells i).center) (cold : (cells i).center.frozen.val = 0)
    (before : (cells i).center.age.val ≠ s.U-1) :
    z.kind = .member ∧ ripe z.core.val := by
  have live : i.center.2.kind.live := by rw [m];trivial
  have ne : ¬ending i := fun x => before x.1
  have mem : z.kind = .member := by
    rw [f.kind,Control.change,ite_eq_right live.1,ite_eq_right live.2,Control.living,
      Control.timerOut,ite_eq_right (covered_cut m links)]
    dsimp only
    rw [ite_eq_right ne]
    exact m
  have next : z.kind.live := by rw [mem]; trivial
  have eq := f.head next.1
  rw [((f.survivor live next).2.resolve_right (fun n => ne n.1)).2] at eq
  refine ⟨mem,?_,?_⟩
  · have h : z.core.val.age = ageOut i := congrArg Head.age eq
    unfold late
    rw [h,ageOut,ite_eq_right (fun g => g.2 cold)]
    unfold movement marchStep
    dsimp only
    split
    · rename_i g
      rw [(plus_age g.2.2.1).1]
      exact lt_trans old.1 (Nat.lt_succ_self _)
    exact old.1
  have d : z.core.val.doomed =
      if Control.decision i then i.center.2.result.doomed else headDoom i :=
    congrArg Head.doomed eq
  have e : ¬Control.decision i := by
    intro same
    have h := old.1
    unfold late at h
    rw [same.1] at h
    unfold Level.U Level.stop Level.growing at h
    omega
  have off := old.1
  unfold late at off
  rw [d,ite_eq_right e,headDoom_end i (by omega) (fun h => before h.1) quiet]
  exact old.2

end Doom


end Stage

end
end Gacs.Paper.Frontier
