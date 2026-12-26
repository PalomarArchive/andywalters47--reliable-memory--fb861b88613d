module

public import Gacs.Paper.S13.Endpoint

/-! D13.4–13.6. Use the first color variant (Theorems
3.1 and 3.2). The printed disjunction and the reading
required by the surrounding argument are separate. See
#4062. These are the fields consulted by this predicate. -/

@[expose] public section

namespace Gacs.Paper.Thirteen

open MeasureTheory Twelve
open scoped Classical ENNReal
noncomputable section

set_option synthInstance.maxSize 1024
structure Cell (s : Level) extends Head s where
  growing : Bool → Bool
  creating : Bool → Bool
  size : Fin (5*s.Q+1)
  dominant : Bool
  stageStart : Age s
  stageEnd : Fin (s.U+5*s.plan.R*s.Q)
  frozen : ↥(Set.Icc (-(reach:ℤ)) (reach:ℤ))
  deriving Fintype

def fit (_ : Bool) (c d : Bool) := c = d

/-- Fitting and the narrower germ fit of p.136 both
require exactly equality in variant one. -/
theorem fit_one (j : Bool) (c d : Bool) :
    fit (!j) d c ↔ fit j c d ∧ c = d := by simp [fit,eq_comm]

variable {s : Level} (x y : Cell s)

def valid := Twelve.legal x.toHead ∧ (x.doomed = true → ∀ j, x.growing j = false)

def gGrowing := x.stageStart.val + s.plan.R*x.size.val/10 ≤ x.age.val ∧
  x.age.val < x.stageEnd.val

def centerDist := |x.addr.val-center s|
def ahead := centerDist x < centerDist y

def layer := y.age.val ≤ x.age.val ∧ x.age.val ≤ y.age.val + 1
def cutPair := x.age.val = 0 ∧ y.age.val = s.U-1
def common := (ahead x y ∧ layer x y) ∨ (ahead y x ∧ layer y x)
def straddle := (ahead x y ∧ cutPair x y) ∨ (ahead y x ∧ cutPair y x)
def consistentTime := common x y ∨ straddle x y

/-- Both extension kinds, in either physical direction. -/
abbrev along (k : Kind) :=
  (k = .channel false ∨ k = .growth false) ∨ (k = .channel true ∨ k = .growth true)

@[simp] theorem member_off_arm : ¬along .member := by simp [along]
@[simp] theorem germ_off_arm : ¬along .germ := by simp [along]

/-- Carry the logical sender color on a single-work growth link.
A continuing extension keeps its kind and its logical bit. -/
def growthLink (j : Bool) :=
  (x.kind = .member → y.kind = .growth j → x.growing j = true ∧ x.dominant = y.dominant) ∧
  (along x.kind → along y.kind → x.kind = y.kind ∧ x.dominant = y.dominant)

def sameWork (j : Bool) :=
  common x y ∧ y.addr.val = x.addr.val + sign j ∧
  (x.kind = .germ ↔ y.kind = .germ) ∧ growthLink x y j ∧ growthLink y x (!j)

/-- In a witnessed change of work period an old member
cannot have a younger germ as the product of Finish. This
is exactly the false contact excluded by the Purge guard. -/
def validCut (x y : Cell s) :=
  ¬(x.kind = .germ ∧ y.kind = .member ∧ cutPair x y)

structure splitWork (j : Bool) : Prop where
  address : index y.toHead = index x.toHead + sign j
  crossing : straddle x y
  first : validCut x y
  second : validCut y x

def gAgree :=
  x.kind = .germ → y.kind = .germ → gGrowing x → gGrowing y →
  x.size = y.size ∧ x.dominant = y.dominant

def literalSiblings (j : Bool) :=
  x.kind.live ∧ y.kind.live ∧
    (sameWork x y j ∨ (index y.toHead = index x.toHead + sign j ∧ straddle x y) ∨ fit j x.color y.color ∨ gAgree x y)

def siblings (j : Bool) :=
  x.kind.live ∧ y.kind.live ∧ (sameWork x y j ∨ splitWork x y j) ∧
    fit j x.color y.color ∧ gAgree x y

/-- Under the four-way disjunction, any live
nongerm and any live neighbor pass, for all addresses,
ages, and colors. -/
theorem literal_any (j : Bool) (a : x.kind.live) (b : y.kind.live)
    (k : x.kind ≠ .germ) : literalSiblings x y j :=
  ⟨a,b,Or.inr (Or.inr (Or.inr (fun z => False.elim (k z))))⟩

/-- The numbered predicates, with color and germ
consistency required, do enforce time consistency and
color equality on every sibling link. -/
theorem link_facts (j : Bool) (h : siblings x y j) :
    consistentTime x y ∧ x.color = y.color ∧ gAgree x y :=
  ⟨h.2.2.1.elim (fun l => Or.inl l.1) (fun r => Or.inr r.2),
    h.2.2.2.1,h.2.2.2.2⟩

/-- Reversing direction negates the address step. -/
theorem reverse_sign (j : Bool) : sign (!j) = -sign j := by cases j <;> simp [sign]

/-- Reversing a true sibling link preserves all
its conditions, including growth permissions. -/
theorem swap (j : Bool) (h : siblings x y j) : siblings y x (!j) := by
  obtain ⟨a,b,w,c,g⟩ := h
  refine ⟨b,a,?_,Eq.symm c,?_⟩
  · rcases w with ⟨k,z,e,f,i⟩|⟨z,k,p,q⟩
    · left
      unfold sameWork
      rw [Bool.not_not]
      exact ⟨Or.symm k,by rw [reverse_sign]; omega,e.symm,i,f⟩
    · right
      exact ⟨by rw [reverse_sign]; omega,Or.symm k,q,p⟩
  · intro e f i l
    obtain ⟨m,n⟩ := g f e l i
    exact ⟨m.symm,n.symm⟩

/-- The physical comparisons in D13.6 clauses
one and two are exactly the origin and colony tests
of D12.3 on the adjacent sites. -/
theorem positions (j : Bool) (h : siblings x y j) (z : ℤ) :
    (common x y ∧ consistent z x.toHead (neighborSite s z j) y.toHead) ∨
    (straddle x y ∧ Twelve.colony z x.toHead = Twelve.colony (neighborSite s z j) y.toHead) := by
  rcases h.2.2.1 with w|w
  · exact Or.inl ⟨w.1,(adjacent_origin ..).mpr w.2.1⟩
  · exact Or.inr ⟨w.2,(adjacent_colony ..).mpr w.1⟩

end
end Gacs.Paper.Thirteen
