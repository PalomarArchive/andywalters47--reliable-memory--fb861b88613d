module

public import Gacs.Paper.S17.OldShoulder
public import Gacs.Paper.S17.ContactOrRetention

/-! 17.2 → Crossing.steady, Rivets.old and Rivets.issued. Only ask for a physical clock log while both members remain, starting at a true sibling edge. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground atCell)
open Gap15 (Protocol ClearClock near loadAt)
variable {s : Level} {S D : Type} {A : Scene s S D} {x y : ℤ} {Y : Set ℤ} {j : Bool}
    {a b u v d t : Time} {f : Gap15.Fields A} {q n : ℕ} {w : Purging A}
variable {o : ℤ} {rim : Rims s} {i : ℕ}

/-- Lower history evidence of the two signed age writers. The pair
must already be siblings at u and must stay members through b.
No subsequent sibling condition is imposed. -/
def liveClocks (A : Scene s S D) (w : S → Bool) (o : ℤ) (a t : Time) :=
  ∀ i, i+1 < s.Q → ∀ u b, a ≤ u → b ≤ t →
    MemberRun A (baseAt A o i) u b → MemberRun A (baseAt A o (i+1)) u b →
    joint A o u i → edgeLog A w o u b i

/-- A local writer log on each tested pair proves the preservation of
an existing link for both physical directions. -/
theorem liveClocks.keeps {w : S → Bool} (q₀ : liveClocks A w o a t) :
    linkedWhileLive A (rimSpace A o) a t := by
  rintro x ⟨i,iq,rfl⟩ dir ⟨j,jq,pos⟩ u b au bt first second e
  unfold Gap15.neighborsAt at e ⊢
  cases dir
  · have back : near A (near A (baseAt A o i) false) true = baseAt A o i :=
      Gap15.back_site A _ false
    rw [pos,forward_site] at back
    have eq := base_unique back
    subst i
    rw [prior_site] at e second ⊢
    exact Thirteen.swap _ _ _ ((q₀ _ iq _ _ au bt second first (Thirteen.swap _ _ _ e)).kept
      (Thirteen.swap _ _ _ e))
  rw [forward_site] at pos e second ⊢
  have key := base_unique pos
  subst j
  exact (q₀ _ jq _ _ au bt first second e).kept e

/-- A received, directed member assignment is a grant at its very first
date, without asserting any subsequent lifetime. -/
theorem at_issue (a₀ : received A x a v j) :
    ∃ u, a < v ∧ Restored A x j u v v := by
  obtain ⟨e,u,uv,vu,k⟩ := a₀
  refine ⟨u,e.later,uv,vu,e.change,k,le_rfl,?_⟩
  intro i h
  rw [le_antisymm h.2 h.1]
  exact e.new

namespace RepairInterval
variable (r : RepairInterval A (rimSpace A o) a t) (p : Protocol f)
    (stay : Retained A o a d) (dt : d ≤ t)
include r stay dt

/-- Every member still held through the sweep has its full run of
physical tests up to the sweep deadline. -/
theorem runs (x₀ : x ∈ rimSpace A o) (ab : a ≤ b) (bd : b ≤ d)
    (m : member A x b) : MemberRun A x b d := by
  obtain ⟨i,iq,rfl⟩ := x₀
  exact ⟨r.ground,bd,fun _ k => stay.stays i iq b ab bd m _ k.1 k.2,
    fun _ k => (r.tests _ ⟨i,iq,rfl⟩).check (Or.inl rfl) (ab.trans k.1)
      (k.2.trans dt)⟩

include p
/-- At the moment of a directed grant both participants are members
and share the received edge. They therefore have the required physical
runs whenever the ordinary retained branch of the sweep is taken. -/
theorem receiving (x₀ : x ∈ rimSpace A o) (bd : b ≤ d) (m : received A x a b j) :
    a ≤ b ∧ MemberRun A x b d ∧ MemberRun A (near A x j) b d ∧ Gap15.neighborsAt A x j b := by
  obtain ⟨u,ab,g⟩ := at_issue m
  have site := r.payer _ x₀ j _ _ _ ab (bd.trans dt) g
  obtain ⟨held,pair⟩ := g.parent r.ground p (r.tests _ x₀) ab (bd.trans dt)
  exact ⟨ab.le,r.runs stay dt x₀ ab.le bd m.1.new,
    r.runs stay dt site ab.le bd (held.live _ ⟨held.first,le_rfl⟩),pair⟩

end RepairInterval

end
end Gacs.Paper.Seventeen
