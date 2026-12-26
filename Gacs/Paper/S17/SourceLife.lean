module

public import Gacs.Paper.S17.Mature

/-! 17.2 → Crossing.steady. Recover the lifetime that ends in a loss, using an arbitrarily held observation as its starting point. The activation and the donor are on the same physical history. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground atCell)
open Gap15 (Protocol Ingress near)
variable {s : Level} {S D : Type} {A : Scene s S D} {x y : ℤ} {i : ℕ} {j : Bool}
    {a b u v d t : Time} {f : Gap15.Fields A}

/-- A later and shorter tested interval retains the required warm-up checks. -/
theorem FrontTests.narrow (r : FrontTests A x a t) (l : a ≤ b) (e : d ≤ t) :
    FrontTests A x b d :=
  ⟨r.warm.trans l,fun y k v g h => r.test y k v (l.trans_lt g) (h.trans e)⟩

/-- Every location in the tested strip has a real computation check at every
date used by the lifetime argument, even at the end of the strip. -/
theorem FrontTests.check (r : FrontTests A x a t) (k : y = x ∨ ∃ i, y = near A x i)
    (l : a ≤ b) (e : b ≤ t) : guard A.M A.h y b true :=
  (r.test y k b (l.trans_lt (lt_add_of_pos_right _
    (mul_pos (by norm_num) (A.M.P.pos.trans_le A.M.P.ordered)))) e).2

/-- From any observed nonmember to a later member, there is a last requested
entry. Its own grant observation may precede the initially held letter. -/
theorem restoration (g : Ground A) (p : Gap15.Table A) (test : FrontTests A x a t)
    (y : young A x a t) (k : v ≤ t) (m : member A x v)
    (z : ∃ b ∈ Set.Icc a v, ¬member A x b) :
    ∃ u d j, a < d ∧ Restored A x j u d v := by
  obtain ⟨b,b₀,n⟩ := z
  obtain ⟨b',e,h,w,_⟩ := latest g.regular.right g.regular.finite x b
  unfold member at n
  rw [w] at n
  obtain ⟨c,d,_,_,step,dv,old,life⟩ := Gap15.enters g.regular.right g.regular.finite
    (fun x => (A.F x).kind = .member) h (e.trans b₀.2) n m
  have bd : b < d := lt_of_not_ge (fun v₀ => n (by rw [←w]; exact life b ⟨v₀,b₀.2⟩))
  have d₀ := b₀.1.trans_lt bd
  have entrance : Entrance A x (max a c) d := by
    refine ⟨max_lt d₀ step.1,step.2.1,life d ⟨le_rfl,dv⟩,?_⟩
    intro q l₀ h₀
    unfold member
    rw [throughout g.regular.right step ((le_max_right _ _).trans l₀) h₀]
    exact old
  obtain ⟨u,j,l₁,k₁,grant⟩ := entrance.origin p g (test.narrow (le_max_left _ _) le_rfl)
    (dv.trans k) (fun _ i h => y _ ((le_max_left _ _).trans i) h)
  exact ⟨u,d,j,d₀,l₁,k₁,step.2.1,grant,dv,life⟩

/-- A first loss is either of a continuous old holder, or of a member with
a recorded real grant and uninterrupted membership until that very switch. -/
theorem Loss.source (r : Loss A x i v d) (g : Ground A) (p : Gap15.Table A)
    (test : FrontTests A (baseAt A x i) a t) (y : young A (baseAt A x i) a t)
    (k : d ≤ t) :
    holdsMember A x i a v ∨
    ∃ u b j, a < b ∧ Restored A (baseAt A x i) j u b v ∧
      ∀ w, b ≤ w → w < d → MemberRun A (baseAt A x i) b w := by
  by_cases z : holdsMember A x i a v
  · exact .inl z
  have fail : ∃ b ∈ Set.Icc a v, ¬member A (baseAt A x i) b :=
    by_contradiction (fun q => z (fun w f e => by_contradiction (fun n => q ⟨w,⟨f,e⟩,n⟩)))
  obtain ⟨u,b,j,b₀,h⟩ := restoration g p test y (r.lt.le.trans k) (r.held _ le_rfl r.lt) fail
  refine .inr ⟨u,b,j,b₀,h,?_⟩
  intro w l₀ k₀
  refine ⟨g,l₀,?_,fun y z => test.check (Or.inl rfl) (b₀.le.trans z.1)
    (z.2.trans (k₀.le.trans k))⟩
  intro q n
  rcases le_total q v with e|e
  · exact h.held q ⟨n.1,e⟩
  exact r.held _ e (n.2.trans_lt k₀)

/-- The recorded donor remains a Member throughout the interval from its read
to the actual grant. At that grant the two bodies really are siblings. -/
theorem Restored.parent (r : Restored A x j u b v) (g : Ground A) (p : Protocol f)
    (test : FrontTests A x a t) (h : a < b) (k : b ≤ t) :
    MemberRun A (near A x j) u b ∧ siblings (atCell A ⟨x,b⟩) (atCell A ⟨near A x j,b⟩) j := by
  have m : (atCell A ⟨x,b⟩).kind = .member := r.held _ ⟨le_rfl,r.ordered⟩
  obtain ⟨time,clean,side⟩ := past_ready test h k r.before.le r.short
  obtain ⟨latent,due,z,_,_⟩ := r.born.issued m p.heal
  have dim := preceding p.wait g clean latent due r.born.2.2.2 p.ratio
  obtain ⟨life,kin⟩ := p.together_from_dim r.born m g time dim (side j) r.before.le r.short
  obtain ⟨mark,addr,flight⟩ := p.marked_from_dim r.born m g time dim (side j) r.before.le
  have donor : (A.F (A.h (near A x j) u)).kind = .member := by rw [←f.actor]; exact z.1
  have edge : ¬endCell (!j) (A.F (A.h (near A x j) u)).toHead := by
    rw [←f.actor]
    exact fun e => z.2.1 (.inl ⟨z.1,e⟩)
  refine ⟨⟨g,r.before.le,?_,?_⟩,kin⟩
  · intro w c
    have b₀ := flight.flight c.2 (fun _ e => life _ ⟨e.1,e.2.trans c.2⟩)
    exact (retained_donor g b₀ p.renew donor edge mark c.1).1.trans donor
  intro w c
  have lag : A.M.P.upper ≤ 3*A.M.P.upper := le_mul_of_one_le_left zero_le (by norm_num)
  exact (test.test _ (Or.inr ⟨j,rfl⟩) w ((h.trans r.short).trans_le (add_le_add c.1 lag))
    (c.2.trans k)).2

end
end Gacs.Paper.Seventeen
