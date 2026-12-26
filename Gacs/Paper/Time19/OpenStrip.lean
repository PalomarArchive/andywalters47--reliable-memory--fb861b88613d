module

public import Gacs.Paper.Time19.Goal

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open SelfOrg
noncomputable section

theorem huge (g : Goal) : 400000000 ≤ (installed g).plan.R :=
  le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)
