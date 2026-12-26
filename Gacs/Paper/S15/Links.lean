module

public import Gacs.Paper.S14.Crossed

/-! Gács, Definition 15.1, pp.146–147.
Each directed step points forward in time. A
horizontal step may face either direction. Body
coordinates are integers and time is real and
nonnegative, even for a discrete application. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

structure Event where
  x : ℤ
  t : Time
  deriving DecidableEq

variable {s : Level} {S D : Type}

structure Scene (s : Level) (S D : Type) where
  M : Ten.Rob S D
  h : History ℤ S
  F : S → Actor s
  call : Ten.Input (Actor s) → Bool → Kind → Prop

variable (A : Scene s S D) (p q : Event)

def atCell := (A.F (A.h p.x p.t)).toCell

def vertical :=
  p.x = q.x ∧ p.t < q.t ∧ (atCell A p).kind.live ∧
  (∀ i ∈ body p.x A.M.B, ∀ t ∈ Set.Icc p.t q.t, A.h i t ∉ A.M.L.bad) ∧
  ∀ t ∈ Set.Ioo p.t q.t, ¬switch A.h p.x t

def shortLink :=
  vertical A p q ∧ (¬switch A.h p.x p.t ∨ ¬switch A.h q.x q.t)

def formerSiblings :=
  ∃ a b, leftValue A.h p.x p.t a ∧ leftValue A.h q.x p.t b ∧
    siblings (A.F a).toCell (A.F b).toCell true

def rightLink :=
  p.t = q.t ∧ q.x = p.x+A.M.B ∧
  (siblings (atCell A p) (atCell A q) true ∨ formerSiblings A p q) ∧
  ∀ i ∈ Set.Ico (p.x-A.M.B) (p.x+2*A.M.B),
    ∀ t : Time, p.t < t+A.M.P.upper → t ≤ p.t → A.h i t ∉ A.M.L.bad

def horizontal := rightLink A p q ∨ rightLink A q p

def animationRead (j : Bool) :=
  let u := view A.M.L A.F A.M.B (atTime A.h p.t) q.x
  p.x = Ten.shift q.x j A.M.B ∧
  leftValue A.h q.x q.t (A.h q.x p.t) ∧
  (atCell A q).kind ≠ .germ ∧
  Ten.produced A.M.L A.M.Tr
    (Ten.neighborhood A.M.L A.M.B (atTime A.h p.t) q.x) (A.h q.x q.t) ∧
  Fourteen.parent u (atCell A q) (A.call u) j

def parental :=
  p.t+A.M.P.lower/2 ≤ q.t ∧ q.t < p.t+3*A.M.P.upper ∧
  ∃ j, animationRead A p q j

def link := vertical A p q ∨ horizontal A p q ∨ parental A p q

def steep :=
  (vertical A p q ∧ switch A.h p.x p.t ∧ switch A.h q.x q.t) ∨ parental A p q

def flow (p q : Event) (B : ℕ) := p.t ≤ q.t ∧ |p.x-q.x| ≤ B

/-- A parental link as printed carries the
same age and color at the two different dates.
The owner at the earlier date is a live, non-dying
parent at displacement exactly one body. -/
theorem parent_link (e : parental A p q) :
    p.t < q.t ∧ |p.x-q.x| = A.M.B ∧
    (atCell A p).kind.live ∧ (atCell A q).kind.live ∧
    (atCell A p).age = (atCell A q).age ∧ (atCell A p).color = (atCell A q).color ∧
    (A.F (A.h p.x p.t)).dying.self = false := by
  obtain ⟨a,_,j,z,_,_,_,h⟩ := e
  obtain ⟨_,b,c,d,m,_⟩ := parent_site A.M.L A.F h
  have t : 0 < A.M.P.lower/2 := half_pos A.M.P.pos
  refine ⟨(lt_add_of_pos_right _ t).trans_le a,?_,?_,b.1,?_,?_,?_⟩
  · rw [z]
    cases j <;> simp [Ten.shift]
  all_goals simp only [atCell,z]
  · exact b.2.1
  · exact c.symm
  · exact d.symm
  · exact m

/-- Every link moves at most one body in space
and never goes backward in time. -/
theorem displacement (e : link A p q) : flow p q A.M.B := by
  rcases e with h|(⟨t,x,_⟩|⟨t,x,_⟩)|h
  · exact ⟨h.2.1.le,by simp [h.1]⟩
  · exact ⟨t.le,by rw [abs_le,x]; omega⟩
  · exact ⟨t.ge,by rw [abs_le,x]; omega⟩
  · have g := parent_link A p q h
    exact ⟨g.1.le,g.2.1.le⟩

end
end Gacs.Paper.Fifteen
