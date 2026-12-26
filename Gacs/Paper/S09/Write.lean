module

public import Gacs.Paper.S09.Interpreter

/-! Definitions 9.11–9.14 and Algorithm 9.2, including actual rule
text for a one-bit track. Integer end bounds are half open.
A union is given by a fixed list of location triples. -/

@[expose] public section

namespace Gacs.Paper.Nine

open scoped Classical
noncomputable section

open Gacs.Strong (Word Triple)

structure Region where
  field : Slice
  first : ℕ
  past : ℕ

abbrev Location := List Region

def space (L : Location) : Set ℕ := {x | ∃ J ∈ L, J.first ≤ x ∧ x < J.past}

def place (F a b : ℕ) : Region := ⟨⟨.literal F,.literal (F+1)⟩,a,b⟩

def active (Q : ℕ) (Addr : Source) (J : Region) : List Inequality :=
  [([(-1,Addr)],-(J.first:ℤ)), ([(1,Addr)],((min Q J.past : ℕ) : ℤ)-1)]

def atPlace (Q : ℕ) (Addr : Source) (J : Region) (op : Operation) (args : List Source) :
    Instruction := ⟨active Q Addr J,J.field,op,args⟩

def zerosOnes (Q : ℕ) (Addr : Source) (F a m n : ℕ) : Rules :=
  [atPlace Q Addr (place F a (a+m)) (.literal 0) [],
    atPlace Q Addr (place F (a+m) (a+m+n)) (.literal 1) []]

def writeParam (Q : ℕ) (Addr : Source) (J : Region) (i : ℕ) :=
  atPlace Q Addr J (.param i J.first) [Addr]

variable {q : ℕ} (Q : ℕ) (Addr : Source) (r : Triple q)

def address (Addr : Source) (r : Triple q) := asNat (source r Addr)

/-- The two elementary linear tests in a location write mean
exactly that the current address lies within it and within Q. -/
theorem range_test (J : Region) (op : Operation) (args : List Source) :
    enabled (atPlace Q Addr J op args) r ↔
      J.first ≤ address Addr r ∧ address Addr r < min Q J.past := by
  simp [enabled,atPlace,active,holds,address]

/-- At a matching address, any leading one-bit assignment to F
with a single-bit right side wins against the rest of the list. -/
theorem writes_bit (P : Rules) (params : Params) (F a b : ℕ) (op : Operation) (args : List Source)
    (v : F < q) (e : a ≤ address (operand params Addr) r ∧
      address (operand params Addr) r < min Q b) (z : Bool)
    (d : calculate (atPlace Q Addr (place F a b) op args :: P) params 1
      ((args.map (operand params)).map (source r)) r op = [z]) :
    runRules (atPlace Q Addr (place F a b) op args :: P) params r ⟨F,v⟩ = z := by
  let I := atPlace Q Addr (place F a b) op args
  have w : width (specialize params I) r = 1 := by
    simp [I,atPlace,place,width,span,index,specialize,locate,resolve]
  have h : rhs (I::P) params (specialize params I) r = [z] := by
    rw [rhs,w]
    exact d
  have g : valid I.target r := by simp [I,atPlace,place,valid,span,index,v]
  have k := leading I P params r
    ((range_test Q (operand params Addr) r (place F a b) op (args.map (operand params))).2 e) g (by rw [h,w]; rfl)
  rw [h] at k
  change bits (runRules (I::P) params r) F (F+1) = [z] at k
  have s := slice_bit (runRules (I::P) params r) F (F+1) v 0 (by omega)
  rw [k] at s
  exact (Option.some.inj s).symm

/-- The two runs in Algorithm 9.2 write false then true, leaving
all other addresses to the remaining rules. Both runs stop at Q. -/
theorem algorithm92 (P : Rules) (params : Params) (F a m n : ℕ) (v : F < q) :
    let z := atPlace Q Addr (place F a (a+m)) (.literal 0) []
    let o := atPlace Q Addr (place F (a+m) (a+m+n)) (.literal 1) []
    let full := zerosOnes Q Addr F a m n ++ P
    let addr := operand params Addr
    runRules full params r ⟨F,v⟩ =
      if a ≤ address addr r ∧ address addr r < min Q (a+m) then false
      else if a+m ≤ address addr r ∧ address addr r < min Q (a+m+n) then true
      else perform (pfor (P.map (specialize params)) (command (z::o::P) params)) r ⟨F,v⟩ := by
  intro z o full addr
  split
  · rename_i e
    exact writes_bit Q Addr r (o::P) params F a (a+m) (.literal 0) [] v e false (by rfl)
  · rename_i e
    have no : ¬enabled (specialize params z) r := fun k =>
      e ((range_test Q addr r (place F a (a+m)) (.literal 0) []).1 k)
    change runRules (z::o::P) params r ⟨F,v⟩ = _
    rw [runRules,List.map_cons,List.map_cons,perform,pfor_cons,above,disabled _ _ _ _ _ no]
    split
    · rename_i t
      have good : valid o.target r := by simp [o,atPlace,place,valid,span,index,v]
      have h := enabled_write (z::o::P) params (specialize params o) r
        (pfor (P.map (specialize params)) (command (z::o::P) params) r r.2.1)
        ((range_test Q addr r (place F (a+m) (a+m+n)) (.literal 1) []).2 t) good
        (by simp [rhs,o,atPlace,calculate,binary,specialize])
      have d : rhs (z::o::P) params (specialize params o) r = [true] := by
        simp [rhs,width,o,place,atPlace,span,index,calculate,binary,List.ofFn_succ,specialize,locate,resolve]
      rw [d] at h
      change bits (pfor (specialize params o::P.map (specialize params)) (command (z::o::P) params) r r.2.1) F (F+1) = [true] at h
      have k := slice_bit (pfor (specialize params o::P.map (specialize params)) (command (z::o::P) params) r r.2.1)
        F (F+1) v 0 (by omega)
      rw [h] at k
      exact (Option.some.inj k).symm
    · rename_i t
      have off : ¬enabled (specialize params o) r := fun k =>
        t ((range_test Q addr r (place F (a+m) (a+m+n)) (.literal 1) []).1 k)
      rw [pfor_cons,above,disabled _ _ _ _ _ off]
      rfl

end
end Gacs.Paper.Nine
