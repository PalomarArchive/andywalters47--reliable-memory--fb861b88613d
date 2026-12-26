module

public import Gacs.Paper.S04.Proposition417

/-! A checked condition for using the implication on p. 32.
Address alignment is proved from disjoint accepted windows
on each B-spaced line. An idle symbol rules out starts on a
different residue. No fixed residue of the whole line is supplied. -/

@[expose] public section

namespace Gacs.Paper
noncomputable section

variable {A S : Type} {Q B : ℕ} {φ : BlockCode A S Q} {v : Vacancy S}
    {a : Config ℤ S} {w : Config ℤ A} {x : ℤ}

def filled (v : Vacancy S) (B Q : ℕ) (idle : A) (a : Config ℤ S)
    (w : Config ℤ A) :=
  ∀ x, w x ≠ idle → ∃ y, occupied v (a y) ∧ ∃ i : Fin Q, x = seat y B i

def canonicalGaps (v : Vacancy S) (a : Config ℤ S) :=
  ∀ x, a x ∈ v.vacant → a x = v.vac

/-- Two accepted windows at the same residue cannot start
at different addresses in a single colony of an overlap-free
code. This uses exactly the nonzero shift test on p. 31. -/
theorem aligned_recognition (free : overlapFree φ v)
    (base : accepted φ v (segment B Q w x)) {i : Fin Q}
    (other : accepted φ v (segment B Q w (seat x B i))) : i.val = 0 := by
  by_contra nz
  let line : ℕ → A := fun k => w (x+k*B)
  have e : segment B Q w (seat x B i) = fun j : Fin Q => line (i.val+j.val) := by
    funext j
    simp only [segment,line,seat,Nat.cast_add,add_mul,add_assoc]
  rw [e] at other
  exact (not_le.mpr i.isLt) (free line i.val (Nat.pos_of_ne_zero nz) base other)

/-- A field with an occupied start marker cannot identify an
incorrect base in an overlap-free emission with blank gaps. -/
theorem marked_start {idle : A} (pos : 0 < Q)
    (free : overlapFree φ v) (mark : ∀ z, accepted φ v z → z ⟨0,pos⟩ ≠ idle)
    (enc : emits φ v B a w) (fill : filled v B Q idle a w)
    (h : accepted φ v (segment B Q w x)) : occupied v (a x) := by
  have head : w x ≠ idle := by
    simpa only [segment,seat,Nat.cast_zero,zero_mul,add_zero] using mark _ h
  obtain ⟨y,on,i,rfl⟩ := fill _ head
  have start : accepted φ v (segment B Q w y) := by
    apply occupied_accepted
    rw [enc y on,φ.inverse]
    exact on
  have zero := aligned_recognition free start h
  simpa only [seat,zero,Nat.cast_zero,zero_mul,add_zero] using on

/-- Proposition 4.17 for overlap-free block codes carrying
a start marker and canonical gaps. The restriction supplies
a checkable string condition, not a configuration inverse. -/
theorem marked_roundtrip {idle : A} (pos : 0 < Q)
    (free : overlapFree φ v) (mark : ∀ z, accepted φ v z → z ⟨0,pos⟩ ≠ idle)
    (enc : emits φ v B a w) (fill : filled v B Q idle a w)
    (good : separated v (Q*B) a) (blank : canonicalGaps v a) :
    decodeConfig φ v B w = a := by
  refine recovered_configuration enc good fun y off => ?_
  rw [blank y off]
  exact by_contra fun h => marked_start pos free mark enc fill h off

/-- The address test in Example 4.7 is overlap-free. The second
window would put a zero address in the first window's interior. -/
theorem normal_free (fill : Example47.Letter) :
    overlapFree (Example47.code fill) Example47.vacancy := by
  intro w i pos a b
  by_contra! lt
  have v := (Example47.normal_of_accepted a).2 ⟨i,lt⟩ (by
    intro h
    have z := congrArg Fin.val h
    exact pos.ne' z)
  exact v (Example47.normal_of_accepted b).1

end
end Gacs.Paper
