module

public import Gacs.Paper.Time19.Relay

/-! §19.7. The effective entry is the anchor. The second switch after it supplies Rand.
No assumption on old scratch, drawn or retained flags. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19
open Eleven SelfOrg Twelve Thirteen Seventeen Nineteen Twenty Fifteen
open Stage Stage.Pending WorkBand
open scoped Classical
noncomputable section

def Caught {g : Goal} (j : Stage (installed g) g.val) (o : ℤ) (lo hi : Time) (t : ℕ) :=
  WorkBand.Rise j o lo hi 0 (pulse j.s-1) t

end
end Gacs.Paper.Frontier.Time19
