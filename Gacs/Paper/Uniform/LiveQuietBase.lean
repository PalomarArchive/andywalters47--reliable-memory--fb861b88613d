module

public import Gacs.Paper.Uniform.LiveParityGuard

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity.Pulse.BusRun
def clearAt (o : Orders) (k : ℕ) :=
  o.put = none ∧ o.move k = none ∧ o.action k = .keep

end Gacs.Paper.Uniform.Live.Parity.Pulse.BusRun
