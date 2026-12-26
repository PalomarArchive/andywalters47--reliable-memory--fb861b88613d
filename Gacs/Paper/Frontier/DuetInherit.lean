module

public import Gacs.Paper.Frontier.DuetLocalRead

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}

open Fifteen Gap15
namespace Doom

open Seventeen.Locus
variable {j}



/-- A present pitch cannot have received a new grant from any
of the earlier neighbours if their end flags were all set. -/
theorem inherited (f : Gap15.funded j.s) (col : Locus.Column j.A x a t)
    (now : belonging j.A o x t) (date : a ≤ t) (budget : byTime j.s a t n)
    (slack : stopAt j.s + n < j.s.U-1)
    (start : belonging j.A o x a) (closed : shut (j.r.state (j.h x a))) (cold : coldRow j o a)
    (past : ∀ z, a ≤ z → z+j.s.low/4 ≤ t → ∀ y,
      y = x ∨ (∃ r, y = Gap15.near j.A x r) → belonging j.A o y z → shut (j.r.state (j.h y z))) :
    shut (j.r.state (j.h x t)) := by
  have live : Locus.Column.unbroken j.A x a t := by
    by_contra absent
    obtain ⟨u,v,r,found⟩ := col.broken (j.table f) j.orders budget slack now absent
    have issued := (found.grant.issued (found.kept _ ⟨le_rfl,found.latest⟩).2
      (j.protocol f).heal).2.2.1
    have donor := found.parent (j.table f) col
    have blocked := past u found.first.le (found.read.trans found.latest) _ (.inr ⟨r,rfl⟩) donor
    exact issued.2.2.2.2.2.1 ⟨blocked.2.1,blocked.1⟩
  let P := fun c => Twelve.origin x (j.r.state c).toHead = o ∧ (j.r.state c).kind = .member ∧
    shut (j.r.state c)
  have init : P (j.h x a) := ⟨start.1,start.2,closed⟩
  suffices P (j.h x t) from this.2.2
  by_contra bad
  obtain ⟨v,av,vt,sw,no,early⟩ := firstExit (P:=P) j.ground.regular.right
    j.ground.regular.finite date init bad
  have prev (w : Time) (g : w ∈ Set.Ico a v) : belonging j.A o x w :=
    ⟨(early w g.1 g.2).1,(early w g.1 g.2).2.1⟩
  have step := localContinue (fun _ => closed) cold (fun w g h => past w g (h.trans vt))
    av sw (col.check v ⟨av,vt⟩ sw).2 prev (live v ⟨av,vt⟩ sw)
  exact no ⟨step.1.1,step.1.2,step.2.1⟩

end Doom
end Stage
end
end Gacs.Paper.Frontier

