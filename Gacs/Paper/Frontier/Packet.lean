module

public import Gacs.Paper.Frontier.Relay

/-! G → F. Convert §18 timing to §19.4 utility and payload error bounds on the actual block. -/

@[expose] public section

namespace Gacs.Paper.Frontier

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {c : Controls r} {M : Ten.Rob L.S L.D}
    {x y : ℤ} {a b u v t : Time}
variable {S : Type}

/-- A sender's encoded track, with the two possible damaged
pairs (one on the source, one on the route) recorded before
using the timed relay lemma. Each undamaged projection must
be the word at the receiver if its last hop has completed.
The latter is the receiving latch obligation of §18, distinct
from supplying a bound on when a hop occurs. -/
structure Posted (p : Packet s S) (raw : Block S s.Q) (t : Time) (payload : p.Data) where
  sites : Fin 2 → ℕ
  track : Fin (p.length+2*p.t) → Rail
  clock : ∀ i, (track i).read = t
  clean : ∀ i, (∀ j, ¬(sites j ≤ i.val ∧ i.val < sites j + 2)) →
    Moves s (track i)
  fit : ∀ i, due s (track i) ((track i).hops+2*(track i).tail) ≤ t
  latched : ∀ i, (∀ j, ¬(sites j ≤ i.val ∧ i.val < sites j + 2)) →
    (track i).seen (track i).hops (track i).tail t →
      p.read raw i = p.code.encode payload i

/-- The two-pair error bound follows by timing every
undamaged code symbol, with no independence assumption. -/
theorem Posted.close {p : Packet s S} {raw : Block S s.Q} {z : p.Data}
    (d : Posted p raw t z) : Nineteen.close p raw z := by
  refine ⟨d.sites,?_⟩
  intro i ne
  by_contra fail
  have m : ∀ j, ¬(d.sites j ≤ i.val ∧ i.val < d.sites j+2) :=
    fun j k => fail ⟨j,k⟩
  apply ne
  apply d.latched i m
  exact Eq.mp (congrArg ((d.track i).seen (d.track i).hops (d.track i).tail) (d.clock i))
    ((d.clean i m).arrived ((d.fit i).trans_eq (d.clock i).symm))

variable {m : Mail s L.S} {z : U.S}

/-- The utility and all payload projections come from a
single upper symbol at a single chosen date. -/
structure Mailing (r : Reader s L U) (m : Mail s L.S) (t : Time) (z : U.S) where
  hue : Bool
  util : r.tracks.util.Data
  pay : ∀ i, (r.tracks.pay i).Data
  source : z = r.tracks.paint hue (r.tracks.pack util pay)
  first : Posted r.tracks.util m.raw t util
  others : ∀ i, Posted (r.tracks.pay i) m.raw t (pay i)

/-- This is precisely the §19.4 error predicate, before
the Reed–Solomon correction used by §20. -/
theorem Mailing.matches (d : Mailing r m t z) : matchesPacket r m z :=
  ⟨d.hue,d.util,d.pay,d.source,d.first.close,fun i => (d.others i).close⟩

end
end Gacs.Paper.Frontier
