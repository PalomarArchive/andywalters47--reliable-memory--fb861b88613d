module

public import Gacs.Paper.Gap15.Cuts

/-! G → 15.16. Keep the extension clock, membership conditions and possible age writes at the level of local tables. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D}

def extensionKind (k : Kind) := ∃ j, k.extension j

/-- Local table obligations only. Nonmembers do not run
Heal-sync. A new extension uses the actual channel or growth
window. A member animation reads an eligible member donor. -/
structure Table (A : Scene s S D) : Prop where
  budget : funded s
  letter : LetterRules A
  germ : germWrites A
  switch : switchTable A
  slow : ∀ u z, liveChange A u z → (A.F u).kind ≠ .member →
    (A.F z).age = (A.F u).age ∨
    (∃ v : Ten.Input (Cell s), ∃ w, v.center = (A.F u).toCell ∧
      (A.F z).age = (march v w).1.age) ∨ (A.F z).age.val = 0
  place : ∀ i z, Ten.produced A.M.L A.M.Tr i z → (A.F z).kind.live →
    Twelve.legal (A.F z).toHead
  offer : ∀ u j k, A.call u j k → extensionKind k →
    ∃ g : Bool, receiving u (!j) g
  heal : ∀ u j, A.call u j .member → (u.side j).kind = .member
  direction : ∀ u j, A.call u j .member → Seventeen.directionOK j (u.side j).toCell

variable {u t : Time} {x : ℤ}

namespace Table
variable (f : Table A)
include f

/-- Ordinary age increases in a surviving extension or germ
are at most one, even at the zero crossing. -/
theorem unit {a b : S} (h : liveChange A a b) (k : (A.F a).kind ≠ .member) :
    (A.F b).age.val ≤ (A.F a).age.val+1 := by
  rcases f.slow a b h k with v|⟨v,w,e,d⟩|d
  · rw [v]; omega
  · obtain ⟨l,_,p⟩ := march_amount v w
    rw [e] at l p
    change offset (A.F a).age (march v w).1.age =
      ((march v w).1.age.val:ℤ) - (A.F a).age.val at l
    rw [d]
    rw [l] at p
    omega
  · omega

omit f in
/-- Any surviving predecessor is a live transition of the
actual stored letters, to which the switch table applies. -/
theorem vertical (d : producedAt A x u t) (a : (atCell A ⟨x,u⟩).kind.live)
    (b : (atCell A ⟨x,t⟩).kind.live) : liveChange A (A.h x u) (A.h x t) :=
  ⟨⟨_,rfl,d⟩,a,b⟩

/-- Every new live input over a nonliving predecessor was
latent rather than vacant. -/
theorem latent (d : producedAt A x u t) (a : ¬(atCell A ⟨x,u⟩).kind.live)
    (b : (atCell A ⟨x,t⟩).kind.live) : (A.F (A.h x u)).kind = .latent :=
  by_contradiction (fun e => a ⟨fun v => f.letter.fromVac _ _ d v b,e⟩)

/-- A new extension has its donor's age and could not have
been received after the growth window. -/
theorem early (d : producedAt A x u t) (a : ¬(atCell A ⟨x,u⟩).kind.live)
    (b : (atCell A ⟨x,t⟩).kind.live) (e : extensionKind (atCell A ⟨x,t⟩).kind) :
    (ageAt A ⟨x,t⟩).val ≤ stopAt s := by
  have n : (atCell A ⟨x,t⟩).kind ≠ .germ := by
    rintro h
    rw [h] at e
    rcases e with ⟨_,p|p⟩ <;> contradiction
  obtain ⟨j,k,i,c,_,_,_,_,v⟩ := f.letter.writes (atTime A.h u) x _ d (f.latent d a b) b n
  change atCell A ⟨x,t⟩ = _ at v
  rw [v] at e
  obtain ⟨_,m⟩ := f.offer _ _ _ c e
  have cap := m.cap f.budget
  simp only [Bool.not_not] at cap
  rw [ageAt,v]
  exact cap

end Table

end
end Gacs.Paper.Gap15
