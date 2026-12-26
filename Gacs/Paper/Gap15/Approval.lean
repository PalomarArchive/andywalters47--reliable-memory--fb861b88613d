module

public import Gacs.Paper.Gap15.FreshRead

/-! G → 15.16. Use the active and passive member guards to identify the particular physical donor, timer and healing increment. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D}
    {x : ℤ} {u t : Time} {j : Bool}
    {p : Fields A} {w : Dormant A p₁}

def preInput (p : Fields A) (y : Config ℤ S) (x : ℤ) :=
  p.input (ports A.M.L (Ten.neighborhood A.M.L A.M.B y x))

/-- Local projections of Heal.passive, and the rule for
issuing a member request. These inputs use the masked ports
so that a sleeping letter is hidden at its neighbour. -/
structure HealCalls (p : Fields A) (w : Dormant A p₁) : Prop where
  read : ∀ (y : Config ℤ S) x z j,
    Ten.produced A.M.L A.M.Tr (Ten.neighborhood A.M.L A.M.B y x) z →
    (A.F z).kind = .member →
    explains (view A.M.L A.F A.M.B y x) (A.F z).toCell
      (A.call (view A.M.L A.F A.M.B y x)) j →
    Seventeen.reviver (preInput p y x) j (w.wait (y x)) = .animate ∧
    (p.repair z).healing = Seventeen.revivedCount (preInput p y x) j (w.wait (y x))
  write : ∀ i z j, Ten.produced A.M.L A.M.Tr i z → (A.F z).kind = .member →
    (A.F z).wish j = .member → Seventeen.memberWish (p.input (ports A.M.L i)) j

/-- Adjacency identifies the exact underlying state, including
the healing fields which are not in the Actor projection. -/
theorem donorSite (d : Ingress A x u t j) :
    ((ports A.M.L (Ten.neighborhood A.M.L A.M.B (atTime A.h u) x)).side j) =
      A.h (near A x j) u := by
  have a := (explained _ _ _ _ d.explainsAt).2.2.2.2.2.1
  simp only [seen,view,ports,Ten.neighborhood] at a ⊢
  by_cases b : ∃ y, Ten.neighbor A.M.L A.M.B (atTime A.h u) x j y
  · simp only [Ten.port,dite_eq_left b] at a ⊢
    by_cases f : A.M.L.present (atTime A.h u x) ∧ seenLetter A.M.L (atTime A.h u b.choose)
    · simp only [ite_eq_left f,decide_eq_true_eq] at a
      rw [a.1] at f ⊢
      rw [ite_eq_left f.2]
      rfl
    simp [f] at a
  simp [Ten.port,b] at a

/-- Read the real timer and grantor out of the member write.
In particular the child has exactly one more unit of Healing. -/
theorem Ingress.issued (e : Ingress A x u t j) (m : (atCell A ⟨x,t⟩).kind = .member)
    (c : HealCalls p w) :
    (A.F (A.h x u)).kind = .latent ∧ (w.wait (A.h x u)).val = 1 ∧
    Seventeen.canGive (p.repair (A.h (near A x j) u)) j ∧
    (A.F (A.h (near A x j) u)).wish (!j) = .member ∧
    (p.repair (A.h x t)).healing.val = (p.repair (A.h (near A x j) u)).healing.val+1 := by
  have y := e.explainsAt
  simp only [issuer,m,reduceCtorEq,ite_false] at y
  obtain ⟨z,f⟩ := c.read (atTime A.h u) x _ j e.1 m y
  have q := (Seventeen.reviver_iff _ _ _).mp z
  have h := (Seventeen.reviver_data _ _ _ z).2.2.2.2.1
  have got : (preInput p (atTime A.h u) x).side j = p.repair (A.h (near A x j) u) :=
    congrArg p.repair (donorSite e)
  have perm := q.1.1
  have wish := q.1.2.1
  rw [got] at perm wish h
  refine ⟨(explained _ _ _ _ y).2.2.2.2.2.2,q.2.2.2,perm,?_,by rw [f]; exact h⟩
  rw [← p.actor]
  exact wish

end
end Gacs.Paper.Gap15
