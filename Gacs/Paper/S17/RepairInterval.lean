module

public import Gacs.Paper.S17.Support

/-! 17.2 → Crossing.steady. Use the Healing count at each actual grant. Keep the initial members, possible cut and while-live Glue checks explicit. No new-grant survival is an input. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground atCell)
open Gap15 (Protocol ClearClock near loadAt)
variable {s : Level} {S D : Type} {A : Scene s S D} {x y : ℤ} {Y : Set ℤ} {j : Bool}
    {a b u v d t : Time} {f : Gap15.Fields A} {q k : ℕ}

/-- Transport of an already paired edge over two actual, uninterrupted
member lifetimes. A loss on either side ends this test. -/
def linkedWhileLive (A : Scene s S D) (Y : Set ℤ) (a t : Time) :=
  ∀ x ∈ Y, ∀ j, near A x j ∈ Y → ∀ u v, a ≤ u → v ≤ t →
    MemberRun A x u v → MemberRun A (near A x j) u v →
    Gap15.neighborsAt A x j u → Gap15.neighborsAt A x j v

/-- An interval with unspent old members. The two ends are whichever
members were already present at a. Only those members have a retention
requirement. The other inputs concern local checks, ages, and geometry. -/
structure RepairInterval (A : Scene s S D) (Y : Set ℤ) (a t : Time) : Prop where
  ground : Ground A
  tests : ∀ x ∈ Y, FrontTests A x a t
  youngAt : ∀ x ∈ Y, young A x a t
  /-- Check the terminal exclusion only along a member life followed by
  a real loss. A pillar known to survive need not satisfy an age condition. -/
  beforeLoss : ∀ x ∈ Y, ∀ b ∈ Set.Icc a t, member A x b →
    ∀ d ∈ Set.Ioc b t, ¬member A x d → ¬Gap15.terminal (A.F (A.h x b))
  payer : ∀ x ∈ Y, ∀ j u v b, a < v → b ≤ t → Restored A x j u v b → near A x j ∈ Y
  old : ∀ x ∈ Y, member A x a → ∀ b ∈ Set.Icc a t, member A x b
  rear : ∀ x ∈ Y, ¬member A x a → ∀ j, near A x j ∈ Y → member A (near A x j) a →
    endCell j (A.F (A.h (near A x j) a)).toHead ∨
    (near A (near A x j) j ∈ Y ∧ member A (near A (near A x j) j) a ∧
      Gap15.neighborsAt A (near A x j) j a)
  glue : linkedWhileLive A Y a t

/-- On a tested physical read the actual adjacent member is the displayed
side letter, including the younger side of a straddling work period. -/
theorem sibling_support (g : Ground A) (r : guard A.M A.h x b true)
    (h : Gap15.neighborsAt A x j b) (m : member A (near A x j) b) :
    supportsAt (neighborsAt A x b) j := by
  have z : Ten.neighbor A.M.L A.M.B (atTime A.h b) x j (near A x j) := by
    have k := A.M.width
    refine ⟨(g.letters _ h.1).1,(g.letters _ h.2.1).1,?_,?_⟩
    · cases j <;> simp [Gap15.near,Ten.shift,Ten.nearSide] <;> omega
    intro y w e
    have pos := A.M.P.pos.trans_le A.M.P.ordered
    apply r b le_rfl le_self_add b ⟨lt_add_of_pos_right _ (by positivity),le_self_add⟩
    refine ⟨y,Ten.in_I.mpr ?_,e⟩
    cases j <;> simp [Ten.straddles,Gap15.near,Ten.shift] at w ⊢ <;> omega
  have e := Ten.port_of_neighbor A.M.L (g.regular.legal b) z
  have adj : (view A.M.L A.F A.M.B (atTime A.h b) x).adjacent j := by
    have f : A.M.L.fits (A.h x b) (A.h (Ten.shift x j A.M.B) b) := g.fitting _ _ h.2.2.2.1
    simp [view,ports,Ten.neighborhood,e,Gap15.near,(g.letters _ h.1).1,atTime,f]
    exact g.letters _ h.2.1
  have eq := (location A.M.L A.F adj).2.2
  refine ⟨⟨adj,?_⟩,fun _ => ?_⟩ <;> simp only [neighborsAt,basis,eq]
  · exact h
  exact m

/-- Restrict a tested life to any contiguous closed subinterval. -/
theorem MemberRun.during (r : MemberRun A x a t) (l : a ≤ b) (h : b ≤ d) (e : d ≤ t) :
    MemberRun A x b d :=
  ⟨r.ground,h,fun _ u => r.live _ ⟨l.trans u.1,u.2.trans e⟩,
    fun _ u => r.tests _ ⟨l.trans u.1,u.2.trans e⟩⟩

namespace RepairInterval
variable (r : RepairInterval A Y a t)
include r

/-- Every old member has a tested lifetime through any requested endpoint. -/
theorem initial (x₀ : x ∈ Y) (m : member A x a) (l : a ≤ d) (h : d ≤ t) :
    MemberRun A x a d :=
  ⟨r.ground,l,fun _ k => r.old _ x₀ m _ ⟨k.1,k.2.trans h⟩,
    fun _ k => (r.tests _ x₀).check (Or.inl rfl) k.1 (k.2.trans h)⟩

/-- A real grant in this interval occupies an initially missing location.
The predecessor of the new member was latent, not a previous old holder. -/
theorem empty (x₀ : x ∈ Y) (m : Restored A x j u v b) (l : a < v) (e : b ≤ t)
    (p : Protocol f) : ¬member A x a := by
  intro k
  have z := max_lt l m.before
  have h := r.old _ x₀ k _ ⟨le_max_left a u,z.le.trans (m.ordered.trans e)⟩
  have eq := m.born.2.2.2 _ ⟨le_max_right a u,z⟩
  unfold member at h
  rw [eq,(m.born.issued (m.held _ ⟨le_rfl,m.ordered⟩) p.heal).1] at h
  contradiction

/-- The stored load of an entrant exceeds the donor's load at its actual
read by one throughout the observed life, even after intervening updates. -/
theorem number (x₀ : x ∈ Y) (m : Restored A x j u v b) (l : a < v) (e : b ≤ t)
    (p : Protocol f) (c : ClearClock f q) (cost : t < a+(q:Time)*A.M.P.lower) :
    loadAt f ⟨x,b⟩ = loadAt f ⟨near A x j,u⟩ + 1 := by
  have life : MemberRun A x v b :=
    ⟨r.ground,m.ordered,m.held,fun _ k => (r.tests _ x₀).check (Or.inl rfl)
      (l.le.trans k.1) (k.2.trans e)⟩
  exact life.grant c p m.started m.born (e.trans_lt (cost.trans_le (add_le_add_left l.le _)))

end RepairInterval

end
end Gacs.Paper.Seventeen
