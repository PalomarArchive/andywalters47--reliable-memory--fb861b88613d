module

public import Gacs.Paper.Gap15.ClockVoteBody
public import Gacs.Paper.Uniform.LiveVote

/-! G · §16.4 → §§19–20. Read the panel through the local alphabet. A legal occupied call at age Process minus one selects a real three-way vote. Later calls at Process keep that result. -/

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

namespace Ballot
variable {j} {i : ℕ} {d : Bool}

open Uniform.Live

abbrev Panel (j : Stage p e) := j.L.S → Fin 3 → Bool

def readsFrom (j : Stage p e) (panel : Panel j) :=
  ∀ y z, Ten.allowed j.M.L j.M.Tr y z → (j.cell z).2.kind ≠ .vac →
    (j.cell z).2.result.doomed =
      if (j.cell y).2.core.val.age.val+1 = j.s.process then elect (panel y)
      else (j.cell y).2.result.doomed

structure Election (j : Stage p e) (panel : Panel j) (x : ℤ) (u v : Time) (d : Bool) : Prop where
  call : PhysicalRead j.A x u v
  phase : ageAt j x u + 1 = j.s.process
  rise : ageAt j x v = j.s.process
  input : elect (panel (j.h x u)) = d
  output : result j x v = d

variable {panel : Panel j}

theorem ballot_call (law : readsFrom j panel) (r : MemberRun j.A x a b)
    (g : PairGrid j.A.h x x a b) (on : i < g.n)
    (change : j.h x (g.date (i+1)) ≠ j.h x (g.date i)) :
    ∃ t, PhysicalRead j.A x t (g.date (i+1)) ∧ j.h x t = j.h x (g.date i) ∧
      result j x (g.date (i+1)) =
        if ageAt j x t + 1 = j.s.process then elect (panel (j.h x t)) else result j x t := by
  obtain ⟨w,read,eq⟩ := PairGrid.active (A:=j.A) g r on change
  have active : (j.cell (j.h x (g.date (i+1)))).2.kind = .member :=
    r.live _ ⟨(g.point on).1,(g.point on).2.1⟩
  refine ⟨w,read,eq,law (j.h x w) (j.h x (g.date (i+1))) ⟨_,rfl,read.called⟩ ?_⟩
  rw [active]
  decide

end Ballot
end Stage

end
end Gacs.Paper.Frontier
