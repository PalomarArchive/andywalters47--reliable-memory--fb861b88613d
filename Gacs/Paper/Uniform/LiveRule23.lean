module

public import Gacs.Paper.Uniform.LiveRail23
public import Gacs.Paper.Uniform.LiveMailWide

/-! One law for every stored plane: a slot does what its order code says,
read from the previous row. It holds for the narrow bits the receiver does
not own and for every column of the wide rows. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.Line23
open Twelve Seventeen Template Access Mail
open scoped Classical Template.Eval
noncomputable section

variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s} {n : ℕ}

abbrev staged (v : Literal p m) (d : Seed s) (n : ℕ) (y : ℤ) : Orders :=
  Deck23.stage s.next (looks (input (d.site v 0 n y).blur))

/-- A plane of bits on the line obeys the staged orders at the slots in `S`. -/
structure Law (v : Literal p m) (d : Seed s) (w : Spot → Thread) (pay : Bool) (S : ℕ → Prop)
    (n : ℕ) : Prop where
  hold : ∀ y x b, occupiedSlot pay x → S x → code (staged v d n y) x b = idle →
    w (n+1,y) (Slot.box x b) = w (n,y) (Slot.box x b)
  zero : ∀ y x b, occupiedSlot pay x → S x → code (staged v d n y) x b = (none,.fill false) →
    w (n+1,y) (Slot.box x b) = false
  next : ∀ y x b a u, occupiedSlot pay x → S x → occupiedSlot pay u →
    code (staged v d n y) x b = Mail.read a (Slot.box u b) →
    w (n+1,y) (Slot.box x b) = w (n,fromAddr y a) (Slot.box u b)

def thin (v : Literal p m) (d : Seed s) : Spot → Thread := fun z => (d.memo v 0 z.1 z.2).narrow
def broad (v : Literal p m) (d : Seed s) (j : Fin (Seed.width s)) : Spot → Thread := fun z q =>
  if e : q < Twenty.mailCount s then d.array v (0+z.2) z.1 (Twenty.mailAt ⟨q,e⟩) j else false

def Spare (x : ℕ) := ∀ b, Fit23.owned (Slot.box x b) = false

theorem spare_link (k l pay : Bool) : Spare (Slot.link k l pay) := by
  intro b; cases k <;> cases l <;> cases pay <;> cases b <;> decide

section laws
variable (ck : Clocked v d n) {job : Wave.Triple s} (fee : Funded v (task job))
    (md : p.mode = .guarded)
    (young : ∀ y, (d.port v 0 n y).center.here.age < s.next.compute)
include ck

theorem raw {x : ℕ} (k : occupiedSlot false x) (y : ℤ) (b : Bool) (a : Option Bool) :
    lines (atSide (looks (input (d.site v 0 n y).blur)) a) (Slot.box x b) =
      thin v d (n,fromAddr y a) (Slot.box x b) := by
  rw [lines,feed,ite_eq_left (k.stored b)]
  cases a with
  | none => rfl
  | some u =>
    change (Access.side u (d.site v 0 n y).blur).old.narrow _ = _
    rw [Seed.neighbor ck]
    rfl

include fee md young

theorem thin_law : Law v d (thin v d) false Spare n := by
  have go (y : ℤ) (x : ℕ) (b : Bool) (k : occupiedSlot false x) (f : Spare x) :
      thin v d (n+1,y) (Slot.box x b) =
        weave (looks (input (d.site v 0 n y).blur)) (Live.mirror (staged v d n y)) (Slot.box x b) :=
    thin_step ck fee md (young y) _ ((k.fits b).trans (by decide)) (f b)
  constructor
  · intro y x b k f c
    have g := congrArg Prod.fst c
    have z := congrArg Prod.snd c
    simp only [Mail.code,idle] at g z
    rw [go y x b k f]
    simp only [weave,Live.mirror,k.stored b,k.shared b,↓reduceIte,
      Bool.not_true,Bool.false_eq_true,Option.any_none,g,z]
    rfl
  · intro y x b k f c
    have g := congrArg Prod.fst c
    have z := congrArg Prod.snd c
    simp only [Mail.code] at g z
    rw [go y x b k f]
    simp only [weave,Live.mirror,k.stored b,k.shared b,↓reduceIte,
      Bool.not_true,Bool.false_eq_true,Option.any_none,g,z]
    rfl
  intro y x b a u k f l c
  have g := congrArg Prod.fst c
  have z := congrArg Prod.snd c
  rw [go y x b k f,← raw ck l y b a]
  cases a <;> simp only [Mail.code,Mail.read] at g z <;>
    simp only [weave,Live.mirror,k.stored b,k.shared b,↓reduceIte,
      Bool.not_true,Bool.false_eq_true,Option.any_none,g,z]
  rfl

open Twenty in
theorem broad_law (room : Slot.boxes ≤ mailCount s) (pay : Bool) (j : Fin (Seed.width s)) :
    Law v d (broad v d j) pay (fun _ => True) n := by
  have nil (y : ℤ) : (staged v d n y).put = none := (Deck23.stage_only _ _).1
  have at_ {x : ℕ} (k : occupiedSlot pay x) (b : Bool) : Slot.box x b < mailCount s :=
    (k.fits b).trans_le room
  have val {x : ℕ} (k : occupiedSlot pay x) (b : Bool) (z : Spot) :
      broad v d j z (Slot.box x b) = d.array v (0+z.2) z.1 (mailAt ⟨_,at_ k b⟩) j :=
    congrFun (f:=fun _ : Unit => _) (g:=fun _ : Unit => _) (funext fun _ => dite_eq_left (at_ k b)) ()
  have go (y : ℤ) (x : ℕ) (b : Bool) (k : occupiedSlot pay x) :=
    wide_step ck fee md (young y) (y:=y) ⟨_,at_ k b⟩
  constructor
  · intro y x b k _ c
    have g := congrArg Prod.fst c
    have z := congrArg Prod.snd c
    simp only [Mail.code,idle] at g z
    rw [val k,val k,go y x b k]
    simp only [Command.sent,Command.offer,Seed.activeOrder,expected,nil,g,z]
    rfl
  · intro y x b k _ c
    have g := congrArg Prod.fst c
    have z := congrArg Prod.snd c
    simp only [Mail.code] at g z
    rw [val k,go y x b k]
    simp only [Command.sent,Command.offer,Seed.activeOrder,expected,nil,g,z]
    rfl
  intro y x b a u k _ l c
  have g := congrArg Prod.fst c
  have z := congrArg Prod.snd c
  have small : Orders.small (n:=mailCount s) (Slot.box u b) = some ⟨_,at_ l b⟩ :=
    dite_eq_left (at_ l b)
  rw [val k,val l,go y x b k]
  have back : d.array v (0+fromAddr y a) n = atSide (d.pack v 0 n y) a := by
    rw [Seed.array_at ck]
    cases a <;> simp [fromAddr]
  rw [back]
  cases a with
  | none =>
    simp only [Mail.code,Mail.read] at g z
    have q : Orders.gate s (.copy (none,Slot.box u b)) = some (.copy (none,⟨_,at_ l b⟩)) := by
      change (Orders.small (n:=mailCount s) (Slot.box u b) >>= fun b =>
        some (none,b)) >>= (fun z => some (LaneOp.copy z)) = _
      rw [small]; rfl
    simp only [Command.sent,Command.offer,Seed.activeOrder,expected,nil,g,z,q]
    rfl
  | some a =>
    simp only [Mail.code,Mail.read] at g z
    have q : Orders.shift s (some (a,Slot.box u b)) = some (a,⟨_,at_ l b⟩) := by
      change (Orders.small (n:=mailCount s) (Slot.box u b) >>= fun b => some (a,b)) = _
      rw [small]; rfl
    simp only [Command.sent,Command.offer,Seed.activeOrder,expected,nil,g,q]
    rfl
end laws

end
end Gacs.Paper.Uniform.Live.Desk.Wave.Line23
