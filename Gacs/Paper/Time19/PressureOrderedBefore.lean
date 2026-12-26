module

public import Gacs.Paper.Time19.PressureJoinCensus

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)
variable {g : Goal} {e : Round g}
variable {c : ℤ} {i k : Address e.j.s} {b q t u : Time} {r : Bool}

theorem orderedBefore : OrderedBefore := by
  intro seed g e c b cap clear h
  have pairs : ∀ t ≤ b, pairedAt e c t := by
    intro t dt
    apply pairBefore seed g e c t (dt.trans cap) (clear.earlier dt)
    intro u older early
    have hi := early.trans dt
    exact (quiet seed g e c u (hi.trans cap) (clear.earlier hi)
      (h u hi (older.trans_le (Nat.floor_mono dt)))).2
  obtain ⟨f,counter⟩ := priorLaw h
  refine ⟨cap,clear,⟨f,?_⟩,pairs⟩
  suffices ∀ n : ℕ, ∀ t : Time, ⌊t⌋₊ = n → t ≤ b → ∀ i : Address e.j.s, stands e c i t →
      alignedStamp f (col e.j c i.val t).core.val from fun u ut i st => this _ u rfl ut i st
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t stamp upper k live
    obtain ⟨q,older,lag,present,read,hist⟩ := previous (seed g e.j) (clear k t upper live).1
      (upper.trans cap) live.on
    change Follows (atCol e.j c k.val q) (col e.j c k.val t) at read
    have early := (le_self_add.trans lag).trans upper
    have prev := ih _ (older.trans_eq stamp) q rfl early
    rcases previousKind read (((installed g).present _ _).mp present) live.on with old|born
    · have was : stands e c k q := hist.stood live ⟨old,
        (congrArg Subtype.val (captured read old live.on).1).symm.trans live.addr⟩
      exact stampStep read old live.on (huge g) (was.valid seed (early.trans cap)
        (clear.earlier early)) (was.ready seed clear cap early).2.2.1 (prev k was)
        (fun due => counter _ ⟨early,older.trans_le (Nat.floor_mono upper)⟩ k ⟨was,due⟩)
    have eq := read.activation (fun h => h.2 born) (live.on.trans_ne (by decide : Kind.germ ≠ .vac))
    change (col e.j c k.val t).core.val = (change (atCol e.j c k.val q)).core.val at eq
    rw [eq]
    apply stampWake (huge g) (change_latent _ read.clean born) born (read.kind.symm.trans live.on)
    intro r see germ bid place
    rw [←eq,live.addr] at place
    let v := ((atCol e.j c k.val q).side r).2
    have side := sameRootSide (j:=e.j) (c:=c) (i:=k) (r:=r) (q:=q) see place
    change col e.j c v.core.val.addr.val q = v at side
    have was : markedAt e (body e.j c v.core.val.addr.val) v.core.val.addr.val q := ⟨by
      change (col e.j c v.core.val.addr.val q).kind = _
      rw [side];exact germ,by
      change (col e.j c v.core.val.addr.val q).core.val.addr.val = _
      rw [side]⟩
    have source := hist.source live was place (wokenOff seed (upper.trans cap) (clear k t upper live).1 hist.lt.le place was (by
      change (col e.j c v.core.val.addr.val q).sprout.wish _ = _
      rw [side];exact bid))
    have h := prev _ source
    rw [side] at h
    exact h

theorem Ordered.before (h : Ordered e c b) (dt : t ≤ b) : Ordered e c t := by
  obtain ⟨f,pay⟩ := h.rules
  exact ⟨dt.trans h.cap,h.clear.earlier dt,⟨f,pay.before dt⟩,fun _ a => h.paired _ (a.trans dt)⟩

theorem Ordered.bound (h : Ordered e c b) (seed : Seeded) (mid : k.val = center e.j.s)
    (st : stands e c i b) : drift e.j.s i ≤ sizeAt e c k b := by
  obtain ⟨_,book⟩ := h.rules
  exact reachBound seed h.cap h.clear book h.paired st mid

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
