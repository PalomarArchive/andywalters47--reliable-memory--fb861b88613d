module

public import Gacs.Paper.S15.Selection

/-! Condition 13.10 and the part of
Algorithm 19.12 needed in the proof on
p.158. Project Kind, Addr and Age only.
The payload and new work period fields
are not addressed here. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level}

def asAddress (x : Cell s) : Address s :=
  ⟨index x.toHead,by
    have e := (located 0 x.toHead).1
    unfold innerAddr at e
    rw [Set.mem_Ico]
    omega⟩

def finishPiece (x : Cell s) : Kind × Address s × Age s :=
  if x.doomed = true ∨ (x.kind = .germ ∧ ¬innerAddr s x.addr.val) then
    (.latent,x.addr,x.age)
  else
    (if x.kind = .germ ∨ ∃ j, x.kind = .growth j then .member else x.kind,
      asAddress x,⟨0,by have := long_age s; omega⟩)

def liveFinish (x y : Cell s) :=
  cut s x.age.val ∧ finishPiece x = (y.kind,y.addr,y.age)

def switchesAsPrinted (x y : Cell s) :=
  (x.kind = y.kind ∧ x.addr = y.addr) ∨ liveFinish x y

variable {x y : Cell s}

/-- Every survivor of Finish is
assigned the previous within-colony
residue, with zero age. An outer germ
does not survive this operation. -/
theorem finish_survives (h : liveFinish x y) (l : y.kind.live) :
    x.age.val = s.U-1 ∧ y.age.val = 0 ∧ y.addr.val = index x.toHead ∧
      (x.kind = .germ → innerAddr s x.addr.val) ∧
      (y.kind = .member ∨ x.kind = y.kind) := by
  obtain ⟨u,e⟩ := h
  unfold finishPiece at e
  split at e
  · exact False.elim (l.2 (congrArg Prod.fst e).symm)
  rename_i c
  simp only [Prod.mk.injEq] at e
  refine ⟨u,by rw [← e.2.2],by rw [← e.2.1]; rfl,
    fun k => by_contradiction (fun b => c (Or.inr ⟨k,b⟩)),?_⟩
  have a := e.1
  split at a
  · exact Or.inl a.symm
  exact Or.inr a

/-- A surviving cell with a new
address was formerly an outer nongerm.
Its new raw origin is exactly its
previous colony, and its age is zero. -/
theorem changed_origin (x y : Cell s) (z : ℤ) (l : y.kind.live)
    (h : switchesAsPrinted x y)
    (g : Twelve.origin z x.toHead ≠ Twelve.origin z y.toHead) :
    liveFinish x y ∧ x.kind ≠ .germ ∧ ¬innerAddr s x.addr.val ∧
    Twelve.origin z y.toHead = Twelve.colony z x.toHead ∧
      y.age.val = 0 := by
  rcases h with t|t
  · exact False.elim (g (by unfold Twelve.origin; rw [t.2]))
  have e := finish_survives t l
  have m : Twelve.origin z y.toHead = Twelve.colony z x.toHead := by
    unfold Twelve.origin Twelve.colony
    rw [e.2.2.1]
  have n : ¬innerAddr s x.addr.val :=
    fun w => g (((inner_iff z _).mpr w).symm.trans m.symm)
  exact ⟨t,fun f => n (e.2.2.2.1 f),n,m,e.2.1⟩

variable {S D : Type} (A : Scene s S D)
def switchTable :=
  ∀ u v, liveChange A u v → switchesAsPrinted (A.F u).toCell (A.F v).toCell

/-- This transition test suffices for
the germ-to-nongerm age premise in the
trace calculation. -/
theorem germ_cut (r : switchTable A) : germFinish A := by
  intro w v u k m
  rcases r w v u with l|l
  · exact False.elim (m (l.1.symm.trans k))
  exact l.1

end
end Gacs.Paper.Fifteen
