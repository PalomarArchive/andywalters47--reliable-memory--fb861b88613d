module

public import Gacs.Paper.S09.Write

/-! Definition 9.14 and the common program-writing lines in
Algorithms 9.7 and 19.5. The instructions below have ordinary
linear guards, binary descriptions and explicit source fields. -/

@[expose] public section

namespace Gacs.Paper.Nine

open scoped Classical
noncomputable section

open Gacs.Strong (Word Triple)
variable {q : ℕ} (Q : ℕ) (Addr : Source) (F a b : ℕ)

def withParam (i : ℕ) (P : Rules) : Rules := writeParam Q Addr (place F a b) i :: P

/-- One execution of Write-param at address a+j writes bit j
of the named string, using its actual position in this rule list.
A successful read is required. -/
theorem param_at (i : ℕ) (P : Rules) (args : Params) (r : Triple q)
    (v : F < q) (j : ℕ) (adr : address (operand args Addr) r = a+j) (lt : a+j < min Q b)
    (z : Bool) (h : (parameter (withParam Q Addr F a b i P) args i)[j]? = some z) :
    runRules (withParam Q Addr F a b i P) args r ⟨F,v⟩ = z := by
  have e : a ≤ address (operand args Addr) r ∧ address (operand args Addr) r < min Q b := by omega
  apply writes_bit Q Addr r P args F a b (.param i a) [Addr] v e z
  change [bitAt (parameter (withParam Q Addr F a b i P) args i) (address (operand args Addr) r - a)] = _
  rw [adr,Nat.add_sub_cancel_left,bitAt,h]
  rfl

def outputAt (F : ℕ) (y : Option Bits) := y.bind (fun s => s[F]?)

/-- Encoding, parsing and executing the transition at a+j
writes bit j of the program's own text, including the encoding
of this very Write-param instruction. -/
theorem my_rules (P : Rules) (args : Params) (r : Triple q)
    (v : F < q) (j : ℕ) (adr : address (operand args Addr) r = a+j) (lt : a+j < min Q b)
    (h : j < (rules.write (withParam Q Addr F a b 0 P)).length) :
    let D := withParam Q Addr F a b 0 P
    outputAt F (interpret (formInput D args r)) = (rules.write D)[j]? := by
  intro D
  change j < (rules.write D).length at h
  have e := param_at Q Addr F a b 0 P args r v j adr lt ((rules.write D)[j])
    (List.getElem?_eq_getElem h)
  rw [interpret_text,outputAt,Option.bind_some]
  simp only [List.getElem?_ofFn, dite_eq_left v, List.getElem?_eq_getElem h]
  exact congrArg some e

/-- The same rule handles Frame, Height and other ordinary
named strings, whose contents may differ between levels. -/
theorem named_at (i : ℕ) (P : Rules) (args : Params) (r : Triple q)
    (v : F < q) (j : ℕ) (adr : address (operand args Addr) r = a+j) (lt : a+j < min Q b)
    (s : Bits) (name : args[i]? = some s) (h : j < s.length) :
    let D := withParam Q Addr F a b (i+1) P
    outputAt F (interpret (formInput D args r)) = s[j]? := by
  intro D
  have e := param_at Q Addr F a b (i+1) P args r v j adr lt s[j]
    (by simp [parameter,name,List.getElem?_eq_getElem h])
  rw [interpret_text,outputAt,Option.bind_some]
  simp only [List.getElem?_ofFn, dite_eq_left v, List.getElem?_eq_getElem h]
  exact congrArg some e

/-- If the designated location fits the string, the
simultaneous writes put every bit in order on that track.
This specifies the whole text without making the length of
that text part of the instruction itself. -/
theorem full_text (P : Rules) (args : Params) (r : ℕ → Triple q) (v : F < q)
    (fit : a + (rules.write (withParam Q Addr F a b 0 P)).length ≤ min Q b)
    (adr : ∀ x < min Q b, address (operand args Addr) (r x) = x) :
    let D := withParam Q Addr F a b 0 P
    List.ofFn (fun j : Fin (rules.write D).length =>
      runRules D args (r (a+j.val)) ⟨F,v⟩) = rules.write D := by
  intro D
  apply List.ext_getElem
  · rw [List.length_ofFn]
  intro j h k
  have lt : a+j < min Q b := by dsimp [D] at k; omega
  rw [List.getElem_ofFn]
  exact param_at Q Addr F a b 0 P args _ v j (adr _ lt) lt _ (List.getElem?_eq_getElem k)

end
end Gacs.Paper.Nine
