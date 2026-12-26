module

public import Gacs.Paper.Gap15.ClockVoteTest

/-! G · §16.4 → §§19–20. After local correction the origin of a split can be remote from the edge. A dispute found after return also counts over the full interval. -/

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

variable {panel : Panel j}

def reached (j : Stage p e) (o : ℤ) (a : Time) (k : ℕ) :=
  j.s.process ≤ ageAt j (Nineteen.place j.s o k) a + 1

theorem conflict.widen (h : conflict j panel o a b) (early : t ≤ a) :
    conflict j panel o t b := by
  obtain ⟨i,il,k,kr,l,r,left,right,⟨m,u,v,lo,stop,f⟩,⟨n,s,z,hi,fin,g⟩,bad,dis⟩ := h
  exact ⟨i,il,k,kr,l,r,left,right,⟨m,u,v,early.trans_lt lo,stop,f⟩,
    ⟨n,s,z,early.trans_lt hi,fin,g⟩,bad,dis⟩

end Ballot
end Stage

end
end Gacs.Paper.Frontier
