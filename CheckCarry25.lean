module

public import Cont32.Ink
public import CheckZero25

@[expose] public section

/- Test the change of machine, before the final growth proof is plugged in.
   This implication does not give an unconditional continuous process. -/
#check (Cont32.theorem32_grow :
  (∀ G : Cont32.Ground, Carried.Gacs.Paper.Race.BlockGrowth G) → Gacs.Paper.Continuous.Target)
#print axioms Cont32.origin
#print axioms Cont32.theorem32_grow
