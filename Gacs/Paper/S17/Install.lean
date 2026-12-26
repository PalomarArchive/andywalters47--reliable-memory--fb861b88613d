module

public import Gacs.Paper.S17.Stay

/-! Lemma 17.2 → §20. Identify the first successful animation
or the precise physical reason the targeted front lost its place.
The dates are switches and reads of the same robust history. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input Rob)
variable {s : Level} {S D : Type} {M : Rob S D} {h : History ℤ S} {x : ℤ}
    {a t b u : Time} {p : Portal s M}

def awaiting (p : Portal s M) (z : S) := M.L.present z ∧ (p.repair z).kind ≠ .member

/-- The actual observation associated with the first exit
after an occupied initial switch. All preceding letters still
satisfy the occupied pending test. -/
structure Receipt (p : Portal s M) (h : History ℤ S) (x : ℤ) (a b u : Time)
    (j : Bool) : Prop where
  previous : ∀ v, a ≤ v → v < b → awaiting p (h x v)
  committed : switch h x b
  time : a < u ∧ u+M.P.lower/4 ≤ b ∧ b < u+M.P.upper
  holds : ∀ i ∈ Set.Ico u b, h x i = h x u
  request : offer (localView p h x u) j
  produced : Ten.produced M.L M.Tr (Ten.neighborhood M.L M.B (atTime h u) x) (h x b)
  registered : p.station (h x b) =
    actualReply (localView p h x u) j (p.station (h x u))
  exit : ((p.repair (h x b)).kind = .member ∧
    reviver (localView p h x u) j (p.station (h x u)).passive = .animate) ∨
    (¬M.L.present (h x b) ∧ (localView p h x u).adjacent j = false)

/-- An obstacle served from its initial switch has a receipt
by period 398. An obstructing body can clear earlier than this. -/
theorem receipt (q : passed M h) (r : rightConstant h) (f : finiteSwitches h)
    (d : ∀ v, a ≤ v → v ≤ t → guard M h x v true)
    (g : pursuing p h x a t) (l : a+398*M.P.upper ≤ t)
    (e : switch h x a) (i : awaiting p (h x a)) :
    ∃ b, b ≤ t ∧ ∃ u j, Receipt p h x a b u j := by
  have m : ∃ v, a ≤ v ∧ v ≤ t ∧ ¬awaiting p (h x v) := by
    by_contra! z
    obtain ⟨v,b,k,y⟩ := arrives_from ⟨q,r,f,fun v h₀ h₁ => (z _ h₀ h₁).1,d⟩ g e l
    exact (z _ b k).2 y
  obtain ⟨v,l₀,l₁,m⟩ := m
  obtain ⟨b,ab,bv,b₀,b₁,b₂⟩ := firstExit r f l₀ i m
  have bt := bv.trans l₁
  obtain ⟨c,hc,cb,atc⟩ := prior f (zero_le.trans_lt ab) b₀
  have ac := atc a ab e
  obtain ⟨u,cu,k,w,_,y⟩ := observation q r f hc cb (b₂ _ ac cb.1).1 (d b ab.le bt)
  have au := ac.trans_lt cu
  have ub := (lt_add_of_pos_right _ (by have := M.P.pos; positivity :
    0 < M.P.lower/4)).trans_le k
  obtain ⟨hi,hj⟩ := b₂ _ au.le ub
  obtain ⟨j,o,z⟩ := g u au.le (ub.le.trans bt) hi (by rw [p.kind]; exact hj)
  refine ⟨b,bt,u,j,b₂,b₀,⟨au,k,w⟩,?_,o,y,z _ y,?_⟩
  · exact fun _ v₀ => (throughout r cb (cu.le.trans v₀.1) v₀.2).trans
      (throughout r cb cu.le ub).symm
  have h₀ : ¬((p.station (h x b)).kind ≠ .vac ∧ (p.station (h x b)).kind ≠ .member) := by
    rw [← p.visible,p.kind]
    exact b₁
  rw [z _ y] at h₀
  rw [← p.kind (h x b),p.visible,z _ y,not_not]
  exact exitKind _ j _ o (p.kind _) ((p.visible _).mp hi)
    (by rw [p.kind]; exact hj) h₀

/-- Adjacent offers can never finish by erasure. The member
arrival carries the precise donor call needed for 14.18. -/
theorem installation (q : passed M h) (r : rightConstant h) (f : finiteSwitches h)
    (d : ∀ v, a ≤ v → v ≤ t → guard M h x v true)
    (g : pursuing p h x a t) (l : a+398*M.P.upper ≤ t)
    (e : switch h x a) (i : awaiting p (h x a))
    (k : ∀ u j, a ≤ u → u ≤ t → awaiting p (h x u) →
      offer (localView p h x u) j → (localView p h x u).adjacent j = true) :
    ∃ b, b ≤ t ∧ ∃ u j, Receipt p h x a b u j ∧
      (p.repair (h x b)).kind = .member ∧
      reviver (localView p h x u) j (p.station (h x u)).passive = .animate := by
  obtain ⟨b,y,u,j,z⟩ := receipt q r f d g l e i
  have ub := (lt_add_of_pos_right _ (by have := M.P.pos; positivity :
    0 < M.P.lower/4)).trans_le z.time.2.1
  have h₀ := k u j z.time.1.le (ub.le.trans y) (z.previous u z.time.1.le ub) z.request
  exact ⟨b,y,u,j,z,z.exit.resolve_right (fun h₁ => Bool.noConfusion (h₀.symm.trans h₁.2))⟩

end
end Gacs.Paper.Seventeen
