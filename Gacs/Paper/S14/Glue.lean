module

public import Gacs.Paper.S14.AfterHeal

/-! D13.5 and Lemma 14.19. For ordinary member
links with no age wrap, expose the exact condition
on simultaneous age motions. This tests the local
argument without assuming that the sign tests in
Algorithm 14.23 imply the condition. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level}

def shiftAge (x y : Cell s) := (y.age.val:ℤ) - x.age.val

def inPlace (x y : Cell s) :=
  y.kind = .member ∧ y.color = x.color ∧ y.addr = x.addr ∧ y.age.val < s.U-1

def ordinaryPair (x y : Cell s) (j : Bool) :=
  x.kind = .member ∧ y.kind = .member ∧ ahead x y ∧ sameWork x y j ∧
    fit j x.color y.color ∧ x.age.val < s.U-1 ∧ y.age.val < s.U-1

variable {x y a b : Cell s} {j : Bool}

/-- For a nearer member x and a farther member y,
with addresses and colors fixed and ages away from
a cut, the signed motions must preserve the old
difference in the interval [0,1]. This criterion is
both necessary and sufficient for the next link. -/
theorem glue_iff (h : ordinaryPair x y j) (l : inPlace x a) (r : inPlace y b) :
    siblings a b j ↔
    (x.age.val:ℤ) - y.age.val + shiftAge x a - shiftAge y b ∈ Set.Icc (0:ℤ) 1 := by
  obtain ⟨_,_,k,z,e,_,_⟩ := h
  obtain ⟨p,u,d,_⟩ := l
  obtain ⟨q,v,g,m⟩ := r
  have t : ahead a b := by simpa only [ahead,centerDist,d,g] using k
  rw [Set.mem_Icc]
  unfold shiftAge
  constructor
  · intro a'
    have w := (link_facts _ _ _ a').1
    unfold ahead at t
    simp only [consistentTime,common,straddle,ahead,layer,cutPair] at w
    omega
  · intro a'
    refine ⟨by simp [p,Kind.live],by simp [q,Kind.live],Or.inl
      ⟨Or.inl ⟨t,by unfold layer; omega⟩,?_,?_,?_,?_⟩,?_,?_⟩
    · rw [g,d,z.2.1]
    · simp [p,q]
    · simp [growthLink,q]
    · simp [growthLink,p]
    · rw [u,v]; exact e
    · simp [gAgree,p]

/-- Equal simultaneous age motions preserve
the link in this case. -/
theorem same_step (h : ordinaryPair x y j) (l : inPlace x a) (r : inPlace y b)
    (e : shiftAge x a = shiftAge y b) : siblings a b j := by
  rw [glue_iff h l r,Set.mem_Icc]
  have t := h.2.2.1
  have m := h.2.2.2.1.1
  simp only [common,ahead,layer] at t m
  omega

/-- Checking each new age against the actual
old sibling suffices if the motions cannot have
opposite signs. This is an explicit additional
premise on a pair of applications. -/
theorem both_checked (h : ordinaryPair x y j) (l : inPlace x a) (r : inPlace y b)
    (p : siblings a y j) (q : siblings x b j)
    (d : 0 ≤ shiftAge x a * shiftAge y b) :
    siblings a b j ∧ (a.age = x.age ∨ b.age = y.age) := by
  have x' : inPlace x x := ⟨h.1,rfl,rfl,h.2.2.2.2.2.1⟩
  have y' : inPlace y y := ⟨h.2.1,rfl,rfl,h.2.2.2.2.2.2⟩
  have m := h.2.2.2.1.1
  have t := h.2.2.1
  simp only [common,ahead,layer] at t m
  rw [glue_iff h l y',Set.mem_Icc] at p
  rw [glue_iff h x' r,Set.mem_Icc] at q
  rw [glue_iff h l r,Set.mem_Icc,Fin.ext_iff,Fin.ext_iff]
  rcases (mul_nonneg_iff.mp d) with k|k <;> unfold shiftAge at p q k ⊢ <;> omega

end
end Gacs.Paper.Fourteen
