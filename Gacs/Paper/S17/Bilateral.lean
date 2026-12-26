module

public import Gacs.Paper.S17.Rooted

/-! 17.2 → Crossing.steady. An opposite grant at a marked edge joins both old rims immediately. Isolate any nonmember age cut explicitly. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground atCell)
open Gap15 (Protocol ClearClock near loadAt)
variable {s : Level} {S D : Type} {A : Scene s S D} {x y : ℤ} {Y : Set ℤ} {j : Bool}
    {a b u v d t : Time} {f : Gap15.Fields A} {q n : ℕ} {w : Purging A}

/-- Both original rims have a straight path to the same initially
absent address at one and the same time. -/
def connectedNow (A : Scene s S D) (Y : Set ℤ) (a b : Time) :=
  ∃ x ∈ Y, ¬member A x a ∧ ∀ j, RimRoot A Y a b j x

/-- The sole remaining nonmember case. The original member has just
been lost and the former donor at its last age can see the replacement
at age zero. The donor was present from the grant through this contact. -/
def falseCut (A : Scene s S D) (Y : Set ℤ) (a t : Time) :=
  ∃ x ∈ Y, ∃ j v d b, near A x j ∈ Y ∧ a < v ∧ v < d ∧ d < b ∧ b ≤ t ∧
    MemberRun A (near A x j) v b ∧ member A x v ∧ ¬(A.F (A.h x d)).kind.live ∧
    ¬member A x b ∧ Gap15.neighborsAt A x j b ∧
    cutPair (atCell A ⟨x,b⟩) (atCell A ⟨near A x j,b⟩)

namespace RepairInterval
variable (r : RepairInterval A Y a t)
    (p : Protocol f) (c : ClearClock f q) (cost : t < a+(q:Time)*A.M.P.lower)
include r p c cost

/-- Every member in the tested region lies on a supported line from
an initially retained member, on at least one side. -/
theorem one_root (life : LifeRules A p.kill) (x₀ : x ∈ Y)
    (ab : a ≤ b) (bt : b ≤ t) (m : member A x b) : ∃ j, RimRoot A Y a b j x := by
  by_cases old : member A x a
  · exact ⟨true,.old x₀ old m⟩
  obtain ⟨u,v,j,av,h⟩ := restoration r.ground p.table (r.tests _ x₀) (r.youngAt _ x₀)
    bt m ⟨a,⟨le_rfl,ab⟩,old⟩
  obtain ⟨held,root⟩ := r.rooted p c cost life (healSpan+1) _ x₀ j u v b av bt h
    (f.repair (A.h x b)).healing.isLt
  exact ⟨j,r.step_root p x₀ h av bt held root⟩

/-- An actual replacement from the other side gives two complete rooted
lines at the same date. This includes cases where other members previously
died and no common first-grant order is available. -/
theorem double_root (life : LifeRules A p.kill) (h : newContact f Y a t) :
    falseCut A Y a t ∨ ∃ b ∈ Set.Icc a t, connectedNow A Y a b := by
  obtain ⟨x,x₀,j,u,v,i,b,av,vi,bt,early,short,arm,_,dead,after,ret⟩ := h
  have ab := (av.trans (vi.trans ret.later)).le
  have db := arm.main.paste after
  have live := db.during arm.ordered (vi.le.trans ret.later.le) le_rfl
  have xy : Gap15.neighborsAt A x j b := by
    have eq := Thirteen.swap _ _ _ ret.contact
    rw [Bool.not_not] at eq
    exact eq
  have start := (arm.fresh v le_rfl vi).live _ ⟨le_rfl,le_rfl⟩
  have first : Restored A x j u v v :=
    ⟨early,short,arm.started,arm.grant,le_rfl,fun i h => by rw [le_antisymm h.2 h.1]; exact start⟩
  rcases ret.origin with ⟨o,w,io,m⟩|⟨empty,cut⟩
  · right
    have aw := av.trans (vi.trans (io.trans m.before))
    obtain ⟨given₀,right⟩ := r.rooted p c cost life (healSpan+1) _ x₀ (!j) o w b aw bt m
      (f.repair (A.h x b)).healing.isLt
    have old := r.empty x₀ m aw bt p
    refine ⟨b,⟨ab,bt⟩,x,x₀,old,?_⟩
    have q₀ : loadAt f ⟨x,v⟩ ≤ healSpan := Nat.le_of_lt_succ
      (f.repair (A.h x v)).healing.isLt
    have left := r.ancestry p c cost x₀ first av ((vi.trans ret.later).le.trans bt)
      q₀ (r.rooted p c cost life healSpan) db.first bt ab db
    intro k
    by_cases eq : k = j
    · subst k
      exact .link x₀ old (m.held _ ⟨m.ordered,le_rfl⟩) xy left
    have eq' : k = !j := by cases k <;> cases j <;> first | rfl | exact (eq rfl).elim
    subst k
    exact r.step_root p x₀ m aw bt given₀ right
  exact .inl ⟨x,x₀,j,v,i,b,r.payer _ x₀ j _ _ _ av ((vi.trans ret.later).le.trans bt) first,av,vi,ret.later,bt,live,start,dead,empty,xy,cut⟩

end RepairInterval

end
end Gacs.Paper.Seventeen
