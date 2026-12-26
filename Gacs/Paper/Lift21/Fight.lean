module

public import Gacs.Paper.Lift21.Calls

/-! D → 21.11. Turn the two simultaneous stages into actual calls of 14.16, including its comparison with the far neighbor. -/

@[expose] public section

namespace Gacs.Paper.Lift21

open MeasureTheory Eleven
open scoped Classical ENNReal
noncomputable section

open Twelve Thirteen Fourteen

variable {s : Level} {j : Bool} {a b d : Sprout s}

/-- The defender does not have more digits than the challenger. -/
def matchable (_j : Bool) (a b : Sprout s) := ¬larger b a

/-- The comparison at either read of 14.16 under the two retained
bits. The donor may be larger than the ordinary contest range. -/
theorem wins (a₁ : a.kind = .germ) (b₁ : b.kind = .germ)
    (a₂ : offCount a) (b₂ : gGrowing b.toCell)
    (m : matchable j a b) (i : a.dominant = false) (k : b.dominant = true) :
    gLess j a b := by
  apply (between_germs j a b a₁ b₁).mpr
  exact ⟨b₂,Or.inl a₂,Or.inr ⟨i,k,m⟩⟩

/-- At an interior second cell the agreement clause of 13.6
supplies both of the equalities needed by the second comparison.
At an external cell an extra opponent must be accounted for. -/
def beyond (j : Bool) (a b d : Sprout s) :=
  d.kind.strength < Kind.germ.strength ∨
    d.kind = .germ ∧ offCount d ∧ gGrowing d.toCell ∧
    ((siblings a.toCell d.toCell (!j) ∧ (reached (!j) d → reached (!j) a)) ∨
      (matchable j d b ∧ d.dominant = false))

/-- Obtain the actual second comparison. An unrelated germ
behind a singleton cannot borrow the singleton's random choice. -/
theorem wins_beyond (a₁ : a.kind = .germ) (b₁ : b.kind = .germ)
    (a₂ : gGrowing a.toCell) (b₂ : gGrowing b.toCell)
    (m : matchable j a b) (i : a.dominant = false) (k : b.dominant = true)
    (h : beyond j a b d) : gLess j d b := by
  rcases h with t|⟨p,z',y,⟨v,_⟩|⟨v,e⟩⟩
  · exact ⟨b₁,b₂,Or.inl t⟩
  · obtain ⟨l,z⟩ := v.2.2.2.2 a₁ p a₂ y
    exact wins p b₁ z' b₂ (by unfold matchable larger at m ⊢; rw [←l]; exact m) (z.symm.trans i) k
  · exact wins p b₁ z' b₂ v e k

variable {L : ℕ} {old new now other nextDate : Time}
    {u : Ten.Input (Sprout s)}

/-- An adjacent face at a read of the accepting cell. The wish
is checked on its donor, whereas the target may be a live germ
or have passed through the death timer to the latent state. -/
structure Face (L : ℕ) (old new other nextDate now : Time)
    (u : Ten.Input (Sprout s)) (j : Bool) (r : Time) : Prop where
  donor : PhaseAt L old new now (u.side j)
  edge : freeEnd (u.side j) (!j)
  clear : (u.side j).dying.self = false
  adjacent : u.adjacent j = true
  wish : offerAt (u.side j) r (!j) = some .germ → (u.side j).wish (!j) = .germ
  receiving : u.center.kind = .germ →
    PhaseAt L other nextDate now u.center ∧ gFit j u.center (u.side j) ∧
    matchable j u.center (u.side j) ∧ beyond j u.center (u.side j) (u.side (!j)) ∧ offCount u.center

def responding (u : Ten.Input (Sprout s)) (j : Bool) (r : Time) :=
  (u.center.kind = .germ → action r u j = .die) ∧
  (u.center.kind = .latent → action r u j = .animate)

/-- The simultaneous physical window and favorable retained
bits force both live service and the subsequent latent action. -/
theorem Face.response {r : Time}
    (p : Face L old new other nextDate now u j r)
    (l : 0 < L) (room : 75*(p₂+1) ≤ s.plan.R) (z : r ≤ 3/2)
    (a₀ : interiorDate (stride s L) old new now)
    (b₀ : interiorDate (stride s L) other nextDate now)
    (i : u.center.kind = .germ → u.center.dominant = false)
    (k : (u.side j).dominant = true) : responding u j r := by
  have o := (p.donor.windows l a₀ room r z).1
  have h : waitingOn u j := ⟨p.adjacent,p.clear,p.wish (sends _ _ p.edge o)⟩
  refine ⟨fun g => ?_,takes_latent _ _ _ h⟩
  obtain ⟨phase,f,m,v,q⟩ := p.receiving g
  have w := (phase.windows l b₀ room r z).2
  exact takes_live _ _ _ h g w f
    (wins g p.edge.1 q o.1 m (i g) k) (wins_beyond g p.edge.1 w.1 o.1 m (i g) k v)

end
end Gacs.Paper.Lift21
