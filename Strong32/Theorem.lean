module

public import Strong32.Last
public import Gacs.Theorem32

/-! Gács, math/0003117v2, Theorem 3.2, in the strongest reading (Definition 3.1): ONE rate matrix R and one field F,
constants C and δ, and one function f which tends to zero. For every ε ≤ δ, every rate matrix within ε of R and every
content s of the field, the process from the constant start with content s exists, and it shows a wrong
content at place x and time t with probability below f(t) + C·ε. There is no premise. -/

@[expose] public section

namespace Gacs

theorem theorem32_one_matrix : Paper.Continuous.Strongest :=
  Strong32.strongest_blocks growth_on_all_grounds Cont32.origin

/-- The reading with a matrix for each accuracy follows. -/
theorem theorem32_weak_again : Paper.Continuous.Target := Paper.Continuous.weaken theorem32_one_matrix

end Gacs
#check (Gacs.theorem32_one_matrix : Gacs.Paper.Continuous.Strongest)
#print Gacs.Paper.Continuous.Strongest
#print Gacs.Paper.Continuous.Limit
#print axioms Gacs.theorem32_one_matrix
