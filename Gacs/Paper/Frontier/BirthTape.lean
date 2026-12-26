module

public import Gacs.Paper.Frontier.EarlyBank

/-! §§19.1 and 20.3. The deployed reader has no independent
payload data at any level. Its payload clause on a physical birth
therefore follows for every raw block and every proposed source.
Nothing here discharges the separate utility-code clause. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open Eleven Twelve Nineteen Twenty Gacs.Paper.Uniform Live Live.Access
open scoped Classical
noncomputable section
variable {g : Goal} {K : ℕ} {p : Plan} {v : Literal p 128}
    (a : Assembly.Sized g K v) (j : Stage a.design g.val)

set_option maxRecDepth 3200 in
theorem emptyBirth (e : j.Born) (o : j.SourceRow) (i : Fin j.s.next.P) :
    Nineteen.close (j.r.tracks.pay i) (Nineteen.block j.s j.L j.h e.x e.v) (o.pkts i) := by
  let data : Ribbon.EmptyData (a.frame.lev j.n) a.degree := o.pkts i
  have eq : data = Ribbon.emptyPacket (a.frame.lev j.n) a.degree :=
    funext fun k => Fin.elim0 k
  change Nineteen.close (Ribbon.payPacket a.frame j.n a.scale i)
    (Nineteen.block j.s j.L j.h e.x e.v) data
  rw [eq]
  exact Ribbon.dummy a.scale _ _

end
end Gacs.Paper.Frontier
