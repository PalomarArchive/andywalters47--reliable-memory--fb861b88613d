module

public import Gacs.Paper.Uniform.LiveLocalPacket
public import Gacs.Paper.Uniform.LiveSeparation

/-! §§8.10–11 on the sole §18.5 local slice. Both Cur and
Prev fit the old 128-box budget. The backup cannot receive a
simultaneous posted or peer write and is never reflected onto
the narrow command lane. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy
open Twelve Seventeen Frontier Template Access Twenty
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i j : ℤ} {t n : ℕ}


variable (room : Slot.boxes ≤ mailCount s)

def laneBox (k b : Bool) : Box s :=
  ⟨Slot.box (Slot.inner k) b,lt_of_lt_of_le (by cases k <;> cases b <;> decide) room⟩

theorem roomSaved (k b : Bool) :
    Slot.box (Slot.inner k) b < Slot.boxes ∧
      sharedSlot (Slot.box (Slot.inner k) b) = false :=
  by cases k <;> cases b <;> decide

theorem tight (c : Copy) (b : Bool) :
    (laneBox room c.travel b).val = c.inner + b.toNat := by rfl

def distinct (c : Copy) := c.dst.place ≠ .bank (c.inner+1)

def Spare (c : Copy) (o : Orders) :=
  (∀ z, o.put = some z → c.inner+1 ≠ z.2) ∧ o.move (c.inner+1) = none

variable {c : Copy} {o : Orders}

theorem Bare.spare (g : Bare o) (c : Copy) : Spare c o := by
  refine ⟨by simp [g.1],?_⟩
  exact (Prod.mk.inj (g.2 c.travel true)).1

theorem Spare.dispatch (e : Spare c o) (m : Mutation) (p : Bool) :
    Spare c (c.dispatch m p o) := by
  cases m with
  | keep | clear => exact e
  | move a w =>
    refine ⟨e.1,?_⟩
    change (if c.inner+1 = c.inner then some _ else o.move (c.inner+1)) = none
    rw [ite_eq_right (by omega),e.2]
  | post a =>
    simp only [Copy.dispatch,Copy.write]
    split
    · exact ⟨by simp, e.2⟩
    exact e

theorem Spare.receive (e : Spare c o) (a : ℕ) (b : Letter) :
    Spare c (c.receive a b o) := by
  unfold Copy.receive
  split
  · exact e
  split
  · exact e
  split <;> exact e

theorem Spare.aligned (e : Spare c o) (u : distinct c) (a : ℕ) :
    Spare c (c.aligned a o) := by
  unfold Copy.aligned
  split
  · exact e
  split <;> try exact e
  next x z _ f =>
    have ne : c.inner+1 ≠ z := by intro k;apply u;rw [k];exact f
    exact ⟨by simpa using ne,e.2⟩

theorem Spare.step {l : Leg} (e : Spare l.route o) (u : distinct l.route)
    (s : Level) (i : Ten.Input Courier) : Spare l.route (l.step s i o).2 := by
  unfold Leg.step
  dsimp only
  split_ifs
  · exact e
  · exact e
  · exact e.aligned u _
  exact (e.dispatch _ _).receive _ _

theorem Spare.row (e : Spare c o) :
    without (c.remember o) (laneBox room c.travel true) ∧
      Mail.code (c.remember o) (Slot.inner c.travel) true = Mail.read none c.inner := by
  refine ⟨e.1,?_⟩
  change (o.move (c.inner+1),if c.inner+1 = c.inner+1 then _ else _) = _
  rw [e.2,ite_eq_left rfl];rfl

end
end Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy

