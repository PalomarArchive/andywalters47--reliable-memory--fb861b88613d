module

public import Gacs.Paper.Frontier.Binary

/-! I → F, Algorithm 19.6. Identify the literal output bits
for retirement, growth with a continuing live request,
and upper color. The two approvals precede the four decision bits. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template.Eval
open Twelve Frontier
open Strong (Word)
noncomputable section

inductive Lane
  | kind (i : Fin 3)
  | ask (j : Bool)
  | ink
  deriving Fintype, DecidableEq

variable {m n i : ℕ} {b : Bool} {a : Word m} {c : Word n}
def bears (v : Word n) (i : ℕ) (b : Bool) := ∃ h : i < n, v ⟨i,h⟩ = b

namespace bears
theorem left (e : bears a i b) : bears (Fin.append a c) i b := by
  obtain ⟨h,k⟩ := e
  exact ⟨by omega,(Fin.append_left a c ⟨i,h⟩).trans k⟩

theorem right (e : bears c i b) : bears (Fin.append a c) (m+i) b := by
  obtain ⟨h,k⟩ := e
  exact ⟨by omega,(Fin.append_right a c ⟨i,h⟩).trans k⟩

theorem single (v : Bool) : bears (Binary.bit.put v) 0 v := ⟨by decide,rfl⟩
end bears

open Binary (bit depth timer both kind request head localData)
def skip (j : Bool) := localData.width - if j then 5 else 6

def deathSlot := bit.width + ((both depth).width + ((both bit).width + 0))

/-- §19.7. The low vote lane reads the dying flag, leaving the
three Kind bits of the printed control word intact. -/
def offset (body top : ℕ) : Lane → ℕ
  | .kind k => if k.val = 0 then body - (localData.width - deathSlot) else k.val
  | .ink => top - 2
  | .ask j => body - (localData.width - skip j)

def place (s : Level) := offset (Binary.width s) (head s).width
def expected {s : Level} (d : Control.D s) : Lane → Bool
  | .kind k => if k.val = 0 then d.death.dying else d.kind.strength.testBit k.val
  | .ink => d.core.val.color
  | .ask j => d.approval j

private theorem ask_bit (j : Bool) (d : Control.Local) :
    bears (localData.put d) (skip j) (d.approval j) := by
  simp only [Binary.localData,Binary.pair,Binary.via]
  cases j
  · exact (bears.single _).left.left.right.right.right.right.right
  · exact (bears.single _).right.left.right.right.right.right.right

variable {s : Level} (d : Control.D s)

private theorem req (j : Bool) :
    bears (Binary.code d) (place s (.ask j)) (d.approval j) := by
  have h : skip j ≤ localData.width := by cases j <;> decide
  have a : place s (.ask j) = (Binary.cell s).width + ((both (Binary.address s)).width + ((Binary.number (100*s.U+1)).width + skip j)) := by
    change (Binary.cell s).width + ((both (Binary.address s)).width + ((Binary.number (100*s.U+1)).width + localData.width)) -
      (localData.width - skip j) = _
    omega
  rw [a]
  exact (ask_bit j d.toLocal).right.right.right

private theorem hue :
    bears (Binary.code d) (place s .ink) d.core.val.color := by
  have a : place s .ink = kind.width + ((Binary.address s).width + ((Binary.number s.U).width+0)) := by
    change kind.width + ((Binary.address s).width + ((Binary.number s.U).width + (1 + 1))) - 2 = _
    omega
  rw [a]
  simp only [Binary.code,Binary.record,Binary.cell,Binary.head,Binary.pair,Binary.via]
  iterate 2 apply bears.left
  iterate 3 apply bears.right
  exact (bears.single _).left

theorem rank_bit (i : Fin 3) :
    bears (Binary.code d) i.val (d.kind.strength.testBit i.val) := by
  simp only [Binary.code,Binary.record,Binary.cell,Binary.head,Binary.pair,Binary.via]
  iterate 3 apply bears.left
  exact ⟨i.isLt,rfl⟩

theorem death_bit :
    bears (localData.put d.toLocal) deathSlot d.death.dying := by
  simp only [Binary.localData,Binary.watch,Binary.pair,Binary.via,deathSlot]
  apply bears.left
  iterate 3 apply bears.right
  apply bears.left
  exact (bears.single _).left

private theorem death_lane :
    bears (Binary.code d) (place s (.kind 0)) d.death.dying := by
  have h : deathSlot ≤ localData.width := by decide
  have a : place s (.kind 0) = (Binary.cell s).width + ((both (Binary.address s)).width +
      ((Binary.number (100*s.U+1)).width + deathSlot)) := by
    change (Binary.cell s).width + ((both (Binary.address s)).width +
      ((Binary.number (100*s.U+1)).width + localData.width)) - (localData.width - deathSlot) = _
    omega
  rw [a]
  exact (death_bit d).right.right.right

theorem labelled (l : Lane) :
    bears (Binary.code d) (place s l) (expected d l) := by
  cases l with
  | ask j => exact req d j
  | ink => exact hue d
  | kind i =>
    by_cases h : i.val = 0
    · have hi : i = 0 := Fin.ext h
      subst i
      exact death_lane d
    simp only [place,offset,expected,ite_eq_right h]
    exact rank_bit d i

end
end Gacs.Paper.Uniform.Template.Eval
