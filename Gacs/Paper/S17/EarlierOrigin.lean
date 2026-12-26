module

public import Gacs.Paper.S17.ReadingLine
public import Gacs.Paper.S17.LineEdge

/-! G → 16.1. A live prefix reaching a member through the same column preserves its actual physical colony coordinate. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Gap15.Fields A}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ}

variable {z' : Event}

/-- A receipt cannot predate its donor observation. -/
theorem Path.ordered {last : Event} (route : Path A a o z' last i) :
    z'.t ≤ last.t := by
  induction route with
  | root => exact le_rfl
  | extend _ _ g h => exact h.trans (le_self_add.trans (g.read.trans g.latest))

/-- Legality follows even on a held letter by looking up
its actual last successful switch. -/
theorem Column.legal (c : Column A x a b) (law : Table A)
    (late : a+A.M.P.upper < t)
    (live : (atCell A ⟨x,t⟩).kind.live)
    (seen : viewed A x t) :
    Twelve.legal (atCell A ⟨x,t⟩).toHead := by
  obtain ⟨_,_,_,act⟩ := recent_input c.ground seen live (le_add_self.trans late.le)
  exact law.place _ _ act live

/-- Occupancy leading up to the true grant or final member
retains the colony coordinate, including before a possible Finish. -/
theorem heldFrom.colony (h : heldFrom A o t z') (c : Column A z'.x a b) (law : Table A)
    (late : a+A.M.P.upper < t) (done : z'.t ≤ b)
    (seen : viewed A z'.x z'.t) :
    Twelve.colony z'.x (atCell A ⟨z'.x,t⟩).toHead = o := by
  have lon := c.legal law (late.trans_le h.1) (h.2.2 _ ⟨h.1,le_rfl⟩) seen
  have eq := (placed z'.x _ lon).1 h.2.1.2
  have p : presentResidue A z'.x z'.t (index (atCell A z').toHead) :=
    ⟨h.2.2 _ ⟨h.1,le_rfl⟩,rfl⟩
  have same := (c.preservedFrom law (.inr h.2.2) late h.1 done p).2
  unfold Twelve.colony
  rw [same]
  exact eq.trans h.2.1.1

/-- If the prefix already consists of a member, it also has
the correct unwrapped address and interior origin at the sample. -/
theorem heldFrom.current (h : heldFrom A o t z') (c : Column A z'.x a b) (law : Table A)
    (late : a+A.M.P.upper < t) (done : z'.t ≤ b)
    (seen : viewed A z'.x z'.t) (sample : viewed A z'.x t)
    (actual : (atCell A ⟨z'.x,t⟩).kind = .member) :
    belonging A o z'.x t ∧ innerAddr s (addrAt A ⟨z'.x,t⟩) := by
  have legal := c.legal law late (h.2.2 _ ⟨le_rfl,h.1⟩) sample
  have k := (placed z'.x _ legal).1 actual
  exact ⟨⟨k.symm.trans (h.colony c law late done seen),actual⟩,(inner_iff _ _).mp k⟩

end
end Gacs.Paper.Seventeen.Locus
