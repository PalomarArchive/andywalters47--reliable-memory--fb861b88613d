module

public import Gacs.Paper.Uniform.LivePosted
public import Gacs.Paper.Uniform.LiveBackward

/-! I → §19.5. The copy window in one trial. At each
address the observed left raw utility comes from its last
supplier. At the source only the decoded narrow pins are
prescribed. Every intervening write uses the uniform rule. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk
open Nine Template Access
open scoped Classical Template.Eval
noncomputable section

variable {p : Plan} {m : ℕ} (v : Literal p m) (z : Sample) (k : ℕ)

structure Delivery where
  sample : ℕ → Sample
  path : Geometry.Path (layout (machine v) z) k (fun i => elapsed (sample i))
  address : ∀ i, i ≤ (layout (machine v) z).hops k →
    Boot.ordinal (sample i) = (layout (machine v) z).base+k-i
  present : ∀ i, i ≤ (layout (machine v) z).hops k → Seen v z (sample i)
  previous : ∀ i, i < (layout (machine v) z).hops k →
    Table.data .left (sample i).blur = field (machine v) (sample (i+1))
  source : decoded z (k%z.q) (pins (sample ((layout (machine v) z).hops k)).blur)

namespace Delivery
variable {v z k} (d : Delivery v z k)
include d

theorem copies (j : Job v z) :
    Geometry.Copies (layout (machine v) z) k (fun i => elapsed (d.sample i))
      (fun i => pins (d.sample i).blur)
      (fun i => written (machine v) (d.sample i)) where
  toPath := d.path
  set i h := by
    rw [(d.present i h).step j,d.address i h]
  track i h := fromLeft (d.previous i h)

theorem arrived (j : Job v z) :
    (written (machine v) (d.sample 0)).2 = bitAt (inputsOf z.triple) k :=
  (d.copies j).received.trans (aligned _ z _ k d.path.right d.source)

end Delivery
end
end Gacs.Paper.Uniform.Live.Desk

