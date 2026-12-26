module

public import Gacs.Paper.S10.View
public import Gacs.Paper.S07.PrimVar

/-! §10.2 pp.100–101. False denotes the left, true the right.
B is the common body size on the integer line. The neighborhood
relation applies even when the occupied bases are not aligned. -/

@[expose] public section

namespace Gacs.Paper.Ten

open MeasureTheory
open scoped Classical ENNReal
noncomputable section

structure Alphabet (S D : Type) where
  vacancy : Vacancy S
  bad : Set S
  holes : bad ⊆ vacancy.vacant
  latent : Set S
  sleeping : ∀ s ∈ latent, occupied vacancy s
  fields : S ≃ Bool × D
  /-- Two touching cells are adjacent only if they fit. -/
  fits : S → S → Prop := fun _ _ => True

structure Input (S : Type) where
  center : S
  side : Bool → S
  adjacent : Bool → Bool

def shift (x : ℤ) (j : Bool) (b : ℤ) := if j then x+b else x-b

def nearSide (B : ℕ) (x : ℤ) (j : Bool) (y : ℤ) :=
  if j then x < y ∧ y < x+2*B else x-2*B < y ∧ y < x

def straddles (x y z : ℤ) := x < z ∧ z < y ∨ y < z ∧ z < x

variable {S D : Type} (L : Alphabet S D) {B : ℕ} {x y z : ℤ} {j : Bool}
  {w : Config ℤ S}

def Alphabet.present (s : S) := occupied L.vacancy s
def Alphabet.det (s : S) := (L.fields s).2
def Alphabet.rand (s : S) := (L.fields s).1

def neighbor (B : ℕ) (w : Config ℤ S) (x : ℤ) (j : Bool) (y : ℤ) :=
  L.present (w x) ∧ L.present (w y) ∧ nearSide B x j y ∧
    ∀ z, straddles x y z → w z ∉ L.bad

/-- A separated configuration has at most one neighbor on
either side in the sense of Notation 10.6. -/
theorem neighbor_unique (h : separated L.vacancy B w)
    (a : neighbor L B w x j y) (b : neighbor L B w x j z) : y = z := by
  have e := h x y a.1 a.2.1
  have f := h x z b.1 b.2.1
  have g := h y x a.2.1 a.1
  have r := h z x b.2.1 b.1
  have l := h y z a.2.1 b.2.1
  have k := h z y b.2.1 a.2.1
  have u := a.2.2.1
  have v := b.2.2.1
  cases j <;> simp only [nearSide,Bool.false_eq_true,ite_false,ite_true] at u v <;> omega

def port (B : ℕ) (w : Config ℤ S) (x : ℤ) (j : Bool) : S × Bool :=
  if h : ∃ y, neighbor L B w x j y then
    (w h.choose,decide (h.choose = shift x j B ∧ L.fits (w x) (w h.choose)))
  else (L.vacancy.vac,false)

def neighborhood (B : ℕ) (w : Config ℤ S) (x : ℤ) : Input S :=
  ⟨w x,fun j => (port L B w x j).1,fun j => (port L B w x j).2⟩

/-- On a real link the state and adjacency bit are those
of the unique visible neighbor. -/
theorem port_of_neighbor (h : separated L.vacancy B w) (a : neighbor L B w x j y) :
    port L B w x j = (w y,decide (y = shift x j B ∧ L.fits (w x) (w y))) := by
  have e : ∃ u, neighbor L B w x j u := ⟨_,a⟩
  rw [port,dite_eq_left e,neighbor_unique L h e.choose_spec a]

/-- With no visible neighbor the observed letter is Vac. -/
theorem port_of_absent (h : ¬ ∃ y, neighbor L B w x j y) :
    port L B w x j = (L.vacancy.vac,false) := by
  rw [port,dite_eq_right h]

/-- For unit bodies and two occupied endpoints, the
nonadjacent-neighbor convention reduces to an ordinary link. -/
theorem unit_port (a : L.present (w x)) (b : L.present (w (shift x j 1)))
    (f : L.fits (w x) (w (shift x j 1))) :
    port L 1 w x j = (w (shift x j 1),true) := by
  have h : separated L.vacancy 1 w := fun _ _ _ _ v => by omega
  have k : neighbor L 1 w x j (shift x j 1) := by
    refine ⟨a,b,?_,?_⟩
    · cases j <;> simp [nearSide,shift]
    · intro z r
      cases j <;> simp [straddles,shift] at r <;> omega
  simp only [port_of_neighbor L h k,Nat.cast_one,f,and_self,decide_true]

end
end Gacs.Paper.Ten
