module

public import Gacs.Paper.S17.Join
public import Gacs.Paper.S15.Changes

/-! Lemma 17.2(4) for §20. Translate the preceding shoulder proof
back to Gács's member addresses and modular Ages. Both the ordinary
and the split-work clauses of Definition 13.6 are used. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {x y : Cell s} {j : Bool} {a b : ℤ}

def represents (x : Cell s) (a : ℤ) := (a : ZMod s.U) = x.age.val

def height (x : Cell s) (a : ℤ) := 2*a + centerDist x

def regularMember (x : Cell s) :=
  x.kind = .member ∧ 0 ≤ x.addr.val ∧ x.addr.val < s.Q

structure Matched (x y : Cell s) (j : Bool) : Prop where
  this : regularMember x
  that : regularMember y
  next : y.addr.val = x.addr.val + sign j
  fit : x.color = y.color

/-- Two matched positions have centre distances of opposite parity,
indeed consecutive values, even at the central member. -/
theorem neighbours (h : Matched x y j) :
    centerDist x = centerDist y + 1 ∨ centerDist y = centerDist x + 1 := by
  rw [centerDist,centerDist,h.next]
  cases j <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true] <;>
    rw [abs_eq_max_neg,abs_eq_max_neg] <;> omega

/-- A zero or unit inward age increment is either ordinary or takes
the two actual letters across a permitted Finish cut. -/
theorem unit_layer (p : represents x a) (q : represents y b) (e : a ≤ b) (l : b ≤ a + 1) :
    layer y x ∨ cutPair y x := by
  have k := Fifteen.long_age s
  have : NeZero s.U := ⟨by omega⟩
  have m := x.age.isLt
  have n := y.age.isLt
  unfold represents at p q
  rcases eq_or_lt_of_le e with e|e
  · rw [← e] at q
    have f := congrArg ZMod.val (p.symm.trans q)
    rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt m,Nat.mod_eq_of_lt n] at f
    exact Or.inl ⟨f.le,by omega⟩
  have t : ((x.age.val+1:ℕ):ZMod s.U) = y.age.val := by
    rw [Nat.cast_add,Nat.cast_one,← p,← q,show b = a+1 by omega,Int.cast_add,Int.cast_one]
  have f := congrArg ZMod.val t
  rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt n] at f
  by_cases g : x.age.val + 1 < s.U
  · rw [Nat.mod_eq_of_lt g] at f
    exact Or.inl ⟨by omega,by omega⟩
  rw [show x.age.val+1 = s.U by omega,Nat.mod_self] at f
  exact Or.inr ⟨f.symm,by omega⟩

/-- A height edge of size one between matched members gives the
full sibling relation, including equal colors and both cut orientations. -/
theorem adjacent (h : Matched x y j) (p : represents x a) (q : represents y b)
    (e : height x a = height y b + 1 ∨ height y b = height x a + 1) :
    siblings x y j := by
  obtain ⟨⟨m,px⟩,⟨n,py⟩,r,f⟩ := h
  have i : index y.toHead = index x.toHead + sign j := by
    rw [index,index,Int.emod_eq_of_lt py.1 py.2,Int.emod_eq_of_lt px.1 px.2,r]
  have c : consistentTime x y := by
    unfold height at e
    rcases neighbours (show Matched x y j from ⟨⟨m,px⟩,⟨n,py⟩,r,f⟩) with t|t
    · have g : ahead y x := by unfold ahead; omega
      rcases unit_layer p q (by omega) (by omega) with w|w
      · exact Or.inl (Or.inr ⟨g,w⟩)
      exact Or.inr (Or.inr ⟨g,w⟩)
    have g : ahead x y := by unfold ahead; omega
    rcases unit_layer q p (by omega) (by omega) with w|w
    · exact Or.inl (Or.inl ⟨g,w⟩)
    exact Or.inr (Or.inl ⟨g,w⟩)
  refine ⟨by simp [m,Kind.live],by simp [n,Kind.live],?_,f,by simp [gAgree,m]⟩
  rcases c with v|v
  · exact Or.inl ⟨v,r,by simp [m,n],by simp [growthLink,n],by simp [growthLink,m]⟩
  exact Or.inr ⟨i,v,by simp [validCut,m],by simp [validCut,n]⟩

/-- The local signed difference in the finite rule is the lifted
age difference if the latter is shorter than a half period. -/
theorem delta_lift (p : represents x a) (q : represents y b)
    (m : -(s.U:ℤ) < 2*(b-a)) (n : 2*(b-a) ≤ s.U) :
    offset x.age y.age = b-a := by
  have : NeZero s.U := ⟨by have := Fifteen.long_age s; omega⟩
  unfold Fourteen.offset Eight.amod
  apply (ZMod.valMinAbs_spec _ _).mpr
  exact ⟨by rw [Int.cast_sub,p,q],by omega,by omega⟩

/-- With these short lifts, every sibling edge is a unit height edge
as required to start the shoulder argument. -/
theorem joined_height (h : Matched x y j) (p : represents x a) (q : represents y b)
    (m : -(s.U:ℤ) < 2*(b-a)) (n : 2*(b-a) ≤ s.U) (k : siblings x y j) :
    height x a = height y b + 1 ∨ height y b = height x a + 1 := by
  have d := delta_lift p q m n
  have l := neighbours h
  have g := (link_facts _ _ _ k).1
  unfold height
  rcases g with g|⟨u,z,w⟩|⟨u,z,w⟩
  · have e := (Fifteen.common_offset g).1
    simp only [common,layer,ahead] at g
    omega
  · have e := (Fifteen.cut_offset w z).2
    unfold ahead at u
    omega
  have e := (Fifteen.cut_offset w z).1
  unfold ahead at u
  omega

end
end Gacs.Paper.Seventeen
