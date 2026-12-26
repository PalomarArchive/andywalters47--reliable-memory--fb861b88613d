module

public import Cont32.Lasting
public import Cont32.Slices
public import Cont32.Exists

/-! Theorem 3.2 from the machine. The premises are the two open fields of the discrete proof,
on every ground. Everything else is proved: the clock automaton, its prices, the discrete
proof on any ground, and the passage from slices to the continuous process. -/

@[expose] public section

namespace Cont32

theorem blockSliced (grow : ∀ G : Ground, Carried.Gacs.Paper.Race.BlockGrowth G) (origin : ∀ G : Ground, Carried.Gacs.Paper.Race.OriginTrace G) : Gacs.Paper.Continuous.Sliced :=
  sliced_of (Moved.Gacs.Paper.Frontier.blockUniform grow origin 2 (by norm_num))

/-- Theorem 3.2, given growth and the color field on every ground. The conclusion is the plain statement:
for each allowed error a rate matrix, a field and a distance ε such that for each content s
there is a state a from which every process within ε of the matrix keeps s in the field. -/
theorem theorem32_blocks (grow : ∀ G : Ground, Carried.Gacs.Paper.Race.BlockGrowth G) (origin : ∀ G : Ground, Carried.Gacs.Paper.Race.OriginTrace G) : Gacs.Paper.Continuous.Target :=
  Gacs.Paper.Continuous.target_of_sliced (blockSliced grow origin)

#print axioms blockSliced
#print axioms theorem32_blocks
end Cont32
