module

public import Gacs.Paper.S17.Payment
public import Gacs.Paper.S14.Serve

/-! Lemma 17.2(4–5) for §20. In the finite-domain history of
the robust medium, force actual occupation by a Member or the
removal of an off-grid obstruction. No simultaneous-read
assumption, guessed service date or preset timer. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input Rob)
variable {s : Level} {S D : Type} {M : Rob S D} {h : History ℤ S} {x : ℤ}
    {a t : Time}

structure Portal (s : Level) (M : Rob S D) where
  station : S → Station
  repair : S → Repair s
  kind : ∀ z, (station z).kind = (repair z).kind
  visible : ∀ z, M.L.present z ↔ (station z).kind ≠ .vac

def localView (p : Portal s M) (h : History ℤ S) (x : ℤ) (u : Time) : Input (Repair s) :=
  let r := ports M.L (Ten.neighborhood M.L M.B (atTime h u) x)
  ⟨p.repair (h x u),fun j => p.repair (r.side j),r.adjacent⟩

def actionAt (p : Portal s M) (h : History ℤ S) (x : ℤ) (u : Time) :=
  ∃ j, offer (localView p h x u) j ∧
    ∀ y, Ten.produced M.L M.Tr (Ten.neighborhood M.L M.B (atTime h u) x) y →
      p.station y = actualReply (localView p h x u) j (p.station (h x u))

def pursuing (p : Portal s M) (h : History ℤ S) (x : ℤ) (a t : Time) :=
  ∀ u, a ≤ u → u ≤ t → M.L.present (h x u) → (p.station (h x u)).kind ≠ .member →
    actionAt p h x u

variable {p : Portal s M}

/-- The actual 10.16(e) test and directed 14.20 writes suffice
to force at least one installed member within 399 upper periods
whenever the station remains occupied. -/
theorem arrives (r : IntervalChecks M h x a t) (h₀ : pursuing p h x a t)
    (b : a+399*M.P.upper ≤ t) :
    ∃ u, a ≤ u ∧ u ≤ t ∧ (p.repair (h x u)).kind = .member := by
  by_contra! e
  have g : acts M h x a t (fun z => burden (p.station z)) := by
    intro u z l d q
    have m := r.occupied u l d
    have k : (p.station (h x u)).kind ≠ .member := by rw [p.kind]; exact e _ l d
    obtain ⟨j,f,o⟩ := h₀ _ l d m k
    right
    dsimp only
    rw [o z q]
    exact paid _ j _ f (p.kind _) ((p.visible _).mp m) k
  have l : a ≤ t := le_self_add.trans b
  have m := ready r (fun z => (burden_bound (p.station z)).1) g
    (by norm_num [tau]; exact b)
  have d := ((burden_bound _).2.mp m).resolve_left ((p.visible _).mp (r.occupied _ l le_rfl))
  exact e _ l le_rfl ((p.kind _).symm.trans d)

/-- If no member is permitted on a competing address and an
offer is continuously available there, that body cannot survive
399 upper periods. The first vacant date suffices. -/
theorem vanishes (q : passed M h) (r : rightConstant h) (f : finiteSwitches h)
    (d : ∀ u, a ≤ u → u ≤ t → guard M h x u true)
    (g : pursuing p h x a t) (b : a+399*M.P.upper ≤ t)
    (m : ∀ u, a ≤ u → u ≤ t → (p.repair (h x u)).kind ≠ .member) :
    ∃ u, a ≤ u ∧ u ≤ t ∧ ¬M.L.present (h x u) := by
  by_contra! z
  obtain ⟨u,y,l,e⟩ := arrives ⟨q,r,f,z,d⟩ g b
  exact m _ y l e

/-- From a switch on 398 upper periods suffice. -/
theorem arrives_from (r : IntervalChecks M h x a t) (h₀ : pursuing p h x a t) (first : switch h x a)
    (b : a+398*M.P.upper ≤ t) :
    ∃ u, a ≤ u ∧ u ≤ t ∧ (p.repair (h x u)).kind = .member := by
  by_contra! e
  have g : acts M h x a t (fun z => burden (p.station z)) := by
    intro u z l d q
    have m := r.occupied u l d
    have k : (p.station (h x u)).kind ≠ .member := by rw [p.kind]; exact e _ l d
    obtain ⟨j,f,o⟩ := h₀ _ l d m k
    right
    dsimp only
    rw [o z q]
    exact paid _ j _ f (p.kind _) ((p.visible _).mp m) k
  have l : a ≤ t := le_self_add.trans b
  have m := ready_from r (N := 398) (fun z => (burden_bound (p.station z)).1) g first
    (by exact_mod_cast b)
  have d := ((burden_bound _).2.mp m).resolve_left ((p.visible _).mp (r.occupied _ l le_rfl))
  exact e _ l le_rfl ((p.kind _).symm.trans d)

theorem vanishes_from (q : passed M h) (r : rightConstant h) (f : finiteSwitches h)
    (d : ∀ u, a ≤ u → u ≤ t → guard M h x u true)
    (g : pursuing p h x a t) (first : switch h x a) (b : a+398*M.P.upper ≤ t)
    (m : ∀ u, a ≤ u → u ≤ t → (p.repair (h x u)).kind ≠ .member) :
    ∃ u, a ≤ u ∧ u ≤ t ∧ ¬M.L.present (h x u) := by
  by_contra! z
  obtain ⟨u,y,l,e⟩ := arrives_from ⟨q,r,f,z,d⟩ g first b
  exact m _ y l e

end
end Gacs.Paper.Seventeen
