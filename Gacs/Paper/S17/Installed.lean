module

public import Gacs.Paper.S17.Rise
public import Gacs.Paper.Gap15.Kin

/-! Lemma 17.2(4–5) → §20.2. Join a newly restored
member to its actual donor even after an arbitrary starting
latent counter. The donor's age and color are taken at the
true physical installation date. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground tested atCell)
open Gap15 (Fields Ingress Protocol near)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {a t b u : Time}
    {j c : Bool} {z : Issuer s A.M} {p : Portal s A.M} {f : Gap15.Fields A}

/-- Supply exactly the receiving site and adjacent sites
of the recovering position, for a warm interval of length
three upper dwells through the service deadline. -/
structure FrontTests (A : Scene s S D) (x : ℤ) (a t : Time) : Prop where
  warm : 3*A.M.P.upper ≤ a
  test : ∀ y, (y = x ∨ ∃ i, y = near A x i) → ∀ v, a < v+3*A.M.P.upper → v ≤ t →
    tested A ⟨y,v⟩ ∧ guard A.M A.h y v true

/-- The warm interval supplies the recipient prehistory
and every actual donor test, including the old held read. -/
theorem past_ready (c : FrontTests A x a t)
    (q : a < b) (h : b ≤ t) (p₀ : u ≤ b) (k : b < u+A.M.P.upper) :
    2*A.M.P.upper ≤ u ∧ twoBack A x u ∧
      ∀ j, Gap15.Checked A (near A x j) u b := by
  have e : 2*A.M.P.upper+A.M.P.upper = 3*A.M.P.upper := by ring
  have ab := q.trans k
  have y : ∀ v, u < v+2*A.M.P.upper → a < v+3*A.M.P.upper := by
    intro v l
    exact ab.trans ((add_lt_add_left l _).trans_eq (by rw [add_assoc,e]))
  refine ⟨le_of_add_le_add_right (e.le.trans (c.warm.trans ab.le)),
    fun i early end₀ _ => c.test _ (Or.inl rfl) _ (y _ early) (end₀.trans (p₀.trans h)),
    fun j => ⟨?_,?_⟩⟩
  · intro i l d
    exact c.test _ (Or.inr ⟨j,rfl⟩) _ (y _ (d.trans_le (by
      rw [two_mul,←add_assoc]; exact le_self_add))) (l.trans (p₀.trans h))
  intro i l d _
  exact (c.test _ (Or.inr ⟨j,rfl⟩) _ (y _ (l.trans_le le_self_add)) (d.trans h)).2

/-- A step of the restored front. The receiving member is a
sibling of the actual donor when installed. Its Healing field
is exactly one greater than the donor's at the read. -/
theorem installed (P : Protocol f) (w : Ready A p z c x j a t) (c : FrontTests A x a t)
    (l : a+1823*A.M.P.upper ≤ t) :
    ∃ b, a < b ∧ b ≤ t ∧ switch A.h x b ∧ (atCell A ⟨x,b⟩).kind = .member ∧
      ∃ u i, u+A.M.P.lower/4 ≤ b ∧ b < u+A.M.P.upper ∧ Ingress A x u b i ∧
        siblings (atCell A ⟨x,b⟩) (atCell A ⟨near A x i,b⟩) i ∧
        (f.repair (A.h x b)).healing.val = (f.repair (A.h (near A x i) u)).healing.val+1 := by
  obtain ⟨b,q,g,b₀,m,u,i,h₀,k,e⟩ := w.rise P.table l
  obtain ⟨time,clean,y⟩ := past_ready c q g (le_self_add.trans h₀) k
  obtain ⟨latent,paid₀,_,_,count⟩ := e.issued m P.heal
  have dim := preceding P.wait w.ground clean latent paid₀ e.2.2.2 P.ratio
  obtain ⟨_,sibling⟩ :=
    P.together_from_dim e m w.ground time dim (y i) (le_self_add.trans h₀) k
  exact ⟨b,q,g,b₀,m,u,i,h₀,k,e,sibling,count⟩

end
end Gacs.Paper.Seventeen
