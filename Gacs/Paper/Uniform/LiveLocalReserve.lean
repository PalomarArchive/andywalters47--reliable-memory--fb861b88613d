module

public import Gacs.Paper.Uniform.LiveLane23
public import Gacs.Paper.Uniform.LiveLocalDay
public import Gacs.Paper.Uniform.LiveMailPassage

/-! §§19.8–11. No ordinary assignment of either processing
branch touches either internal mailbox pair. In particular a
new task at the next age cannot erase Prev before a neighbor
takes the last step of the previous leg. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy
open Twelve Seventeen Frontier Template Access Twenty
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i j : ℤ} {t n : ℕ}


def Bare (o : Orders) := o.put = none ∧ ∀ j b, Mail.code o (Slot.inner j) b = Mail.idle

def Preserves (u : Task) := ∀ o, Bare o → Bare (u.assign o)

variable {o : Orders}

theorem startClear (s : Level) (i : Ten.Input Card) :
    Bare (Gacs.Paper.Uniform.Live.Deck23.lanesOf s i {}) :=
  ⟨(Gacs.Paper.Uniform.Live.Deck23.mailOnly _ _).1,fun j b => Gacs.Paper.Uniform.Live.Deck23.spared _ _ _ _ (by cases j <;> decide)⟩

theorem Bare.write (g : Bare o) {k : ℕ} (outside : ∀ j, k ≠ Slot.inner j)
    (b : Bool) (u : Act) : Bare (o.act (Slot.box k b) u) := by
  refine ⟨g.1,fun j y => ?_⟩
  have free := g.2 j y
  have e := (outside j).symm
  simp only [Mail.code,Orders.act,Mail.equality,e,false_and,↓reduceIte]
  exact free

theorem Bare.vote (g : Bare o) {k : ℕ} (outside : ∀ j, k ≠ Slot.inner j)
    (i j b : ℕ) : Bare (o.majority k i j b) :=
  (g.write outside false _).write outside true _

theorem Bare.overlay (g : Bare o) : Bare (Live.overlay o) := by
  have e : ∀ j, markedSlot ≠ Slot.inner j := by intro j;cases j <;> decide
  exact (g.write e false _).write e true _

variable (u : Visit) {n w : ℕ} (c : Command u.s n w) (t k : ℕ) (b : Bool)

theorem repair : Preserves (u.repair b t) := by
  have aux (i t : ℕ) : Preserves (u.onePacket b i t) := by
    intro o g
    unfold Visit.onePacket
    dsimp only
    split_ifs <;> try exact g
    all_goals first
      | exact g.vote (k:=Slot.updated) (by intro j;cases j <;> decide) (Slot.check 0) _ _
      | exact g.vote (k:=Slot.refresh) (by intro j;cases j <;> decide) (Slot.check 0) _ _
      | unfold Visit.slice; dsimp only; split_ifs <;> exact g
      | unfold Visit.nextSlice; split_ifs <;> exact g
      | unfold Visit.slide; split_ifs <;> exact g
  unfold Visit.repair
  dsimp only
  split_ifs <;> first
    | exact aux _ _
    | intro o g; exact g
    | unfold Visit.putFirst; split <;> intro o g <;> exact g

theorem drawers : Preserves (u.fillBank c t) := by
  unfold Visit.fillBank
  dsimp only
  split
  · intro o g
    unfold Visit.doOne
    dsimp only
    split
    · split <;> exact g
    split_ifs <;> first
      | exact g
      | exact g.write (k:=Slot.updated) (by intro j;cases j <;> decide) false _
  exact fun _ g => g

theorem pass : Preserves (u.pass c k t) := by
  unfold Visit.pass
  dsimp only
  split_ifs <;> first
    | exact drawers u c _
    | exact fun _ g => g
    | exact fun _ g => g.overlay
    | unfold Visit.stage; split <;> first | exact fun _ g => g | (split_ifs <;> exact fun _ g => g)
    | unfold Visit.readBack; split <;> first | exact fun _ g => g | (dsimp only; split_ifs <;> exact fun _ g => g)

theorem after : Preserves (u.after c t) := by
  have commit : Preserves (u.commit c) := by
    intro o g
    have h := g.vote (k:=Slot.hold) (by intro j;cases j <;> decide) (Slot.vote 0) (Slot.vote 1) (Slot.vote 2)
    simp only [Visit.commit,assign]
    split
    · exact h.vote (k:=Slot.updated) (by intro j;cases j <;> decide) _ _ _
    exact h
  unfold Visit.after
  dsimp only
  split_ifs <;> first
    | exact pass u c _ _
    | exact fun _ g => g
    | exact commit
    | unfold Visit.restore; split <;> exact fun _ g => g
    | unfold Visit.displays; split <;> exact fun _ g => g

theorem reserve (v : Literal p m) (y : Wave.Triple s) (i : ℤ) (n : ℕ) :
    Preserves (issuedAt v y i n) := by
  unfold issuedAt workJob
  dsimp only
  split
  · exact repair _ _ _
  exact after _ _ _

end
end Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy

