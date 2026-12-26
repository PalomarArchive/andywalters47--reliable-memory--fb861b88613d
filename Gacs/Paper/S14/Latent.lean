module

public import Gacs.Paper.S14.Create

/-! Explicit input triples for the Create guard test.
The conditions of D10.7 and 10.10 are on the transition
table itself, not merely its reachable arguments. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input Alphabet Rules)

variable {S A : Type} (L : Alphabet S A)
  {Tr : Input S → A} {x y a : S}

def oneSide (x : S) (j : Bool) (y : S) (near : Bool) : Input S :=
  ⟨x,fun k => if k = j then y else L.vacancy.vac,
    fun k => if k = j then near else false⟩

/-- An occupied center and a latent neighbor give
a clean triple in 10.7 when the default Vac is clean. -/
theorem real_side (vac : L.vacancy.vac ∉ L.bad)
    (center : x ∉ L.bad) (l : y ∈ L.latent) (j near : Bool) :
    Ten.clean L (oneSide L x j y near) := by
  refine ⟨center,fun k => ?_⟩
  simp only [oneSide]
  split
  · exact fun b => L.sleeping _ l (L.holes b)
  · exact vac

/-- No table fulfilling C10.10 can use the literal
Create bit for an initially raised flag on both an
adjacent latent and a missing neighbor. -/
theorem fails_create (law : Rules L Tr) (vac : L.vacancy.vac ∉ L.bad)
    (p : L.present x) (l : y ∈ L.latent) (j : Bool)
    (w : Counter p₀) (flag : A → Bool)
    (raised : ∀ z ∈ ({(y,true),(L.vacancy.vac,false)} : Set (S × Bool)),
      flag (Tr (oneSide L x j z.1 z.2)) = (createFlag z.2 true w).1) : False := by
  have c : x ∉ L.bad := fun h => p (L.holes h)
  have b : Ten.clean L (oneSide L x j L.vacancy.vac false) :=
    ⟨c,fun k => by simpa [oneSide] using vac⟩
  apply raw_impossible law j (real_side L vac c l j true) b rfl _ _ _ _ _ _ w flag
  · simpa [oneSide] using raised (y,true) (by simp)
  · simpa [oneSide] using raised (L.vacancy.vac,false) (by simp)
  · simp [oneSide]
  · simp [oneSide]
  · simpa [oneSide] using l
  · simpa [oneSide] using (show ¬L.present L.vacancy.vac from fun e => e L.vacancy.empty)
  · simp [oneSide]
  · simp [oneSide]

/-- With latent and vacant neighbors indistinguishable,
any nonvacant output of the isolated Birth rule also
makes every latent letter a potential creator in D10.12. -/
theorem latent_potential (law : Rules L Tr) (h : Ten.produced L Tr (empty L) a)
    (p : L.present a) (l : y ∈ L.latent) (j : Bool) :
    Ten.potential L Tr j y a := by
  have m : L.vacancy.vac ∉ L.bad := h.1.1
  have c := real_side L m m l j false
  have e := law.latentNeighbor _ _ j c h.1 rfl
    (by simp [oneSide,empty]) (by simp [oneSide,empty]) (by simpa [oneSide] using l)
    (fun o => o L.vacancy.empty)
  exact ⟨p,oneSide L L.vacancy.vac j y false,by simp [oneSide],rfl,by simp [oneSide],
    c,h.2.trans e.symm⟩

end
end Gacs.Paper.Fourteen
