module

public import Gacs.Paper.Uniform.EvalPlaces
public import Gacs.Paper.Frontier.Upper
public import Gacs.Paper.Control.Tone

/-! §19.5, §21.4. Painting a record changes exactly one bit of its word. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template.Eval
open Twelve Frontier
open Strong (Word)
open scoped Classical
noncomputable section

theorem read_append {m n : ℕ} (a : Word m) (c : Word n) (i : ℕ) :
    Upper.readBit (Fin.append a c) i = if i < m then Upper.readBit a i else Upper.readBit c (i-m) := by
  unfold Upper.readBit
  by_cases h : i < m
  · rw [ite_eq_left h,dite_eq_left h,dite_eq_left (by omega)]
    exact Fin.append_left a c ⟨i,h⟩
  rw [ite_eq_right h]
  by_cases g : i < m+n
  · rw [dite_eq_left g,dite_eq_left (by omega)]
    have e : (⟨i,g⟩ : Fin (m+n)) = Fin.natAdd m ⟨i-m,by omega⟩ := Fin.ext (by simp; omega)
    rw [e]
    exact Fin.append_right a c _
  rw [dite_eq_right g,dite_eq_right (by omega)]

theorem left_same {m n p : ℕ} {a b : Word m} (c : Word n)
    (h : ∀ k, k ≠ p → Upper.readBit a k = Upper.readBit b k) (i : ℕ) (e : i ≠ p) :
    Upper.readBit (Fin.append a c) i = Upper.readBit (Fin.append b c) i := by
  rw [read_append,read_append,h i e]

theorem right_same {m n p : ℕ} {a b : Word n} (c : Word m)
    (h : ∀ k, k ≠ p → Upper.readBit a k = Upper.readBit b k) (i : ℕ) (e : i ≠ m+p) :
    Upper.readBit (Fin.append c a) i = Upper.readBit (Fin.append c b) i := by
  rw [read_append,read_append]
  by_cases l : i < m
  · rw [ite_eq_left l,ite_eq_left l]
  rw [ite_eq_right l,ite_eq_right l,h (i-m) (by omega)]

theorem swap {m n q p : ℕ} {a b : Word m} (u : Word n) (r : Word q) {c : Bool} (l : p < m)
    (h : ∀ k, Upper.readBit b k = if k = p then c else Upper.readBit a k) (i : ℕ) :
    Upper.readBit (Fin.append (Fin.append b u) r) i =
      if i = p then c else Upper.readBit (Fin.append (Fin.append a u) r) i := by
  rw [read_append,read_append,read_append,read_append,h i]
  split_ifs <;> first | rfl | omega

variable {s : Level}

theorem place_ink (s : Level) :
    place s .ink = Binary.kind.width + ((Binary.address s).width + (Binary.number s.U).width) := by
  change Binary.kind.width + ((Binary.address s).width + ((Binary.number s.U).width + (1 + 1))) - 2 = _
  omega

theorem ink_width (s : Level) : place s .ink < Binary.width s := by
  obtain ⟨h,_⟩ := labelled (Control.blankData s) .ink
  exact h

theorem code_tint (c : Bool) (d : Control.D s) (i : ℕ) :
    Upper.readBit (Binary.code (Control.tint c d)) i =
      if i = place s .ink then c else Upper.readBit (Binary.code d) i := by
  by_cases h : i = place s .ink
  · rw [ite_eq_left h,h]
    obtain ⟨g,e⟩ := labelled (Control.tint c d) .ink
    rw [Upper.readBit,dite_eq_left g,e]
    rfl
  rw [ite_eq_right h]
  rw [place_ink] at h
  have one (x y : Bool) (k : ℕ) (z : k ≠ 0) :
      Upper.readBit (Binary.bit.put x) k = Upper.readBit (Binary.bit.put y) k := by
    unfold Upper.readBit
    rw [dite_eq_right (by change ¬k < 1; omega),dite_eq_right (by change ¬k < 1; omega)]
  have a₂ := left_same (Binary.bit.put d.core.val.doomed) (one c d.core.val.color)
  have a₃ := right_same ((Binary.number s.U).put d.core.val.age) a₂
  have a₄ := right_same ((Binary.address s).put d.core.val.addr) a₃
  have a₅ := right_same (Binary.kind.put d.core.val.kind) a₄
  rw [Nat.add_zero] at a₅
  have a₆ (k : ℕ) (z : k ≠ Binary.kind.width + ((Binary.address s).width + (Binary.number s.U).width)) :
      Upper.readBit ((Binary.cell s).put (Control.tint c d).core.val) k =
        Upper.readBit ((Binary.cell s).put d.core.val) k := by
    simp only [Binary.cell,Binary.pair,Binary.via]
    exact left_same _ a₅ k z
  simp only [Binary.code,Binary.record,Binary.pair,Binary.via]
  exact left_same _ a₆ i h

end
end Gacs.Paper.Uniform.Template.Eval
