module

public import Gacs.Paper.Uniform.LivePortWord

/-! I → 19.5. Compare decoded low lanes to the actual
three argument strings. The hypotheses concern only the
decoder's narrow information and the two Adj-arg bits.
No output bit or preassembled input string is assumed. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk
open Nine Frontier Template
open Strong (Word Triple)
open scoped Classical
noncomputable section

def choose {α : Type} (z : α × α × α) (n : ℕ) : α :=
  if n = 0 then z.1 else if n = 1 then z.2.1 else z.2.2

private theorem trichotomy {n : ℕ} (h : n < 3) : n = 0 ∨ n = 1 ∨ n = 2 := by omega

theorem inputs {q k : ℕ} (v : Triple q) (h : k < 3*q) :
    bitAt (inputsOf v) k = choose v (k/q) ⟨k%q,Nat.mod_lt _ (by omega)⟩ := by
  have u : 0 < q := by omega
  have j := Nat.mod_lt k u
  have a := Nat.mod_add_div k q
  have l : k/q < 3 := (Nat.div_lt_iff_lt_mul u).mpr h
  unfold inputsOf bitAt
  have split : k/q=0 ∨ k/q=1 ∨ k/q=2 := trichotomy l
  rcases split with e|e|e
  · rw [e,Nat.mul_zero,add_zero] at a
    rw [List.getElem?_append_left (by rw [List.length_ofFn]; omega),
      List.getElem?_eq_getElem (by rw [List.length_ofFn]; omega),List.getElem_ofFn,
      Option.getD_some,e]
    exact congrArg v.1 (Fin.ext a.symm)
  · rw [e,Nat.mul_one] at a
    rw [List.getElem?_append_right (by rw [List.length_ofFn]; omega),List.length_ofFn,
      List.getElem?_append_left (by rw [List.length_ofFn]; omega),
      List.getElem?_eq_getElem (by rw [List.length_ofFn]; omega),List.getElem_ofFn,
      Option.getD_some,e]
    exact congrArg v.2.1 (Fin.ext (by dsimp; omega))
  rw [e] at a
  rw [List.getElem?_append_right (by rw [List.length_ofFn]; omega),List.length_ofFn,
    List.getElem?_append_right (by rw [List.length_ofFn]; omega),List.length_ofFn,
    List.getElem?_eq_getElem (by rw [List.length_ofFn]; omega),List.getElem_ofFn,
    Option.getD_some,e]
  exact congrArg v.2.2 (Fin.ext (by dsimp; omega))

def raw (z : Sample) (j : ℕ) :=
  choose (z.data.side false,z.data.center,z.data.side true) j

def decoded (z : Sample) (i : ℕ) (p : Pins) :=
  (∀ j : Fin 3, i ≤ z.trailer → p.data j.val = Upper.readBit (narrow (raw z j.val)) i) ∧
    p.adj = z.data.adjacent

theorem aligned (w : Writer) (z : Sample) (p : Pins) (k : ℕ) (h : k < 3*z.q)
    (a : decoded z (k%z.q) p) :
    (layout w z).tap k p = bitAt (inputsOf z.triple) k := by
  rw [inputs z.triple h]
  let i : Fin z.q := ⟨k%z.q,Nat.mod_lt _ (by omega)⟩
  have b := (Nat.div_lt_iff_lt_mul (show 0 < z.q by omega)).mpr h
  have equal : choose z.triple (k/z.q) =
      Upper.load z.bottom z.slots (raw z (k/z.q))
        (if k/z.q = 1 then z.data.adjacent else fun _ => false) := by
    have e : k/z.q=0 ∨ k/z.q=1 ∨ k/z.q=2 := trichotomy b
    rcases e with e|e|e <;> rw [e] <;> rfl
  rw [equal,onBus]
  let j : Fin 3 := ⟨k/z.q,b⟩
  change (if i.val ≤ z.trailer then
      (if j.val = 0 then p.data 0 else if j.val = 1 then p.data 1 else p.data 2)
    else if j.val = 1 ∧ i.val = z.trailer+1 then p.adj false
    else if j.val = 1 ∧ i.val = z.trailer+2 then p.adj true else false) =
    (if i.val ≤ z.trailer then Upper.readBit (narrow (raw z j.val)) i.val
     else if i.val = z.trailer+1 then
        (if j.val = 1 then z.data.adjacent else fun _ => false) false
     else if i.val = z.trailer+2 then
        (if j.val = 1 then z.data.adjacent else fun _ => false) true else false)
  by_cases e : i.val ≤ z.trailer
  · rw [ite_eq_left e,ite_eq_left e,← a.1 j e]
    rcases trichotomy j.isLt with e|e|e <;> rw [e] <;> rfl
  rw [ite_eq_right e,ite_eq_right e,a.2]
  by_cases x : j.val = 1 <;> simp [x]

end
end Gacs.Paper.Uniform.Live.Desk
