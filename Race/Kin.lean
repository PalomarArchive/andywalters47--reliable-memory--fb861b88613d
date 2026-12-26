module

public import Race.Stump

/-! §§14.5, 14.12, 14.16. Where a germ cell comes from. A germ which was not a germ at its last call is the center
of a home, or it was made by the next cell toward the center of the same home, which had posted an outward order.
Nothing is assumed here about the home being whole. -/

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
variable {g : Goal} {e : Round g} {c : ℤ} {i k : Address e.j.s} {r : Bool} {q t u v : Time}

/-- The cell with address i of the home around c is there. -/
def here (e : Round g) (c : ℤ) (i : Address e.j.s) (t : Time) := markedAt e (body e.j c i.val) i.val t

/-- The whole place of a home lies in the region where the row is known. -/
def roomy (e : Round g) (c : ℤ) := ∀ i : Address e.j.s, coreGuard (installed g).plan e.j.n e.x (body e.j c i.val)

/-- k is the next cell from i toward the center, on side r of i. -/
def inward (i k : Address e.j.s) (r : Bool) := k.val = i.val + sign r ∧ dist e.j k + 1 = dist e.j i

theorem inward.off (h : inward i k r) : dist e.j i ≠ 0 := by have := h.2; omega

/-- A new cell is the center at age 0, or it copies the next cell toward the center: the age, the stage, the size and the bit. -/
theorem madeFull (seed : Seeded) (room : roomy e c) (cap : t ≤ e.stop) (on : here e c i t) (before : u ≤ t)
    (step : Follows (atCol e.j c i.val u) (col e.j c i.val t)) (was : (col e.j c i.val u).kind ≠ .germ) :
    i.val = center e.j.s ∧ (col e.j c i.val t).core.val.age.val = 0 ∨ ∃ k r, inward i k r ∧ here e c k u ∧
      (col e.j c k.val u).sprout.wish (!r) = .germ ∧
      (col e.j c i.val t).core.val.age = (col e.j c k.val u).core.val.age ∧
      (col e.j c i.val t).core.val.stageStart = (col e.j c k.val u).core.val.stageStart ∧
      (col e.j c i.val t).core.val.stageEnd = (col e.j c k.val u).core.val.stageEnd ∧
      (col e.j c i.val t).core.val.size = (col e.j c k.val u).core.val.size ∧
      (col e.j c i.val t).core.val.dominant = (col e.j c k.val u).core.val.dominant := by
  have dormant : (col e.j c i.val u).kind = .latent := by
    by_contra no
    by_cases vac : (col e.j c i.val u).kind = .vac
    · exact step.vacant vac (by rw [show (col e.j c i.val t).kind = .germ from on.1]; decide)
    · exact was (noMembers seed g e _ (room i) u (before.trans cap) ⟨vac,no⟩)
  rcases step.germ dormant on.1 with fresh|⟨r,z,a,germ,near,copy⟩
  · exact .inl ⟨on.2.symm.trans (congrArg (fun x => x.addr.val) fresh),congrArg (fun x => x.age.val) fresh⟩
  right
  have same : (col e.j c i.val t).core.val =
      animate (atCol e.j c i.val u).center.2.core.val ((atCol e.j c i.val u).side r).2.core.val .germ z := copy
  have spot : z.val = i.val := by
    have := on.2
    change (col e.j c i.val t).core.val.addr.val = i.val at this
    rw [same] at this; exact this
  have near : ((atCol e.j c i.val u).side r).2.core.val.addr.val = z.val + sign r := near
  rw [spot] at near
  have side := sameRootSide (i:=i) (j:=e.j) (c:=c) (r:=r) (q:=u) ((animate_iff _ _).mp a.2).2.2 near
  let k : Address e.j.s := ((atCol e.j c i.val u).side r).2.core.val.addr
  have wish : (col e.j c k.val u).sprout.wish (!r) = .germ := by rw [side]; exact a.1.2.2
  have there : here e c k u := by
    refine ⟨?_,?_⟩
    · change (col e.j c k.val u).kind = .germ
      rw [side]; exact germ
    · change (col e.j c k.val u).core.val.addr.val = k.val
      rw [side]
  refine ⟨k,r,⟨near,?_⟩,there,wish,?_⟩
  swap
  · rw [same,side]
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  have way := (wishDue seed (room k) (before.trans cap) there.1 wish).2
  have pos : k.val = i.val + sign r := near
  have label : (col e.j c k.val u).core.val.addr.val = k.val := there.2
  change (|(col e.j c k.val u).core.val.addr.val - center e.j.s|).toNat = 0 ∨
    (!r) = decide (center e.j.s < (col e.j c k.val u).core.val.addr.val) at way
  rw [label] at way
  unfold dist
  rcases way with zero|way
  · have mid : k.val = center e.j.s := by
      have := Int.toNat_eq_zero.mp zero
      have := abs_nonneg (k.val - center e.j.s)
      have := abs_eq_zero.mp (le_antisymm ‹_› this)
      omega
    cases r <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true] at pos <;> omega
  · cases r
    · have := of_decide_eq_true way.symm
      simp only [sign,Bool.false_eq_true,ite_false] at pos
      omega
    · have := of_decide_eq_false way.symm
      simp only [sign,ite_true] at pos
      omega

theorem madeBy (seed : Seeded) (room : roomy e c) (cap : t ≤ e.stop) (on : here e c i t) (before : u ≤ t)
    (step : Follows (atCol e.j c i.val u) (col e.j c i.val t)) (was : (col e.j c i.val u).kind ≠ .germ) :
    i.val = center e.j.s ∧ (col e.j c i.val t).core.val.age.val = 0 ∨ ∃ k r, inward i k r ∧ here e c k u ∧
      (col e.j c k.val u).sprout.wish (!r) = .germ ∧
      (col e.j c i.val t).core.val.age = (col e.j c k.val u).core.val.age := by
  rcases madeFull seed room cap on before step was with h|⟨k,r,a,b,d,f,_⟩
  · exact .inl h
  · exact .inr ⟨k,r,a,b,d,f⟩

end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.madeBy
