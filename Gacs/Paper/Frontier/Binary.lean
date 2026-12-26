module

public import Gacs.Paper.Control.Record

/-! §11.6 → §20. The actual deterministic control alphabet, including arbitrary
vacant records, has a fixed field order and explicit binary indices. Multibit
integers have their least significant bit first. Function fields on directions
are left then right. The header below contains neither bulk payload nor Rand. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Binary

open Eleven Twelve Thirteen Fourteen
open Strong (Word)
open Control (D)

structure Format (α : Type) where
  width : ℕ
  put : α → Word width
  inj : Function.Injective put

variable {α β : Type}

def via (a : Format α) (f : β → α) (e : Function.Injective f) : Format β :=
  ⟨a.width,fun x => a.put (f x),fun _ _ g => e (a.inj g)⟩

def pair (a : Format α) (b : Format β) : Format (α × β) where
  width := a.width + b.width
  put z := Fin.append (a.put z.1) (b.put z.2)
  inj := by
    intro x y e
    apply Prod.ext
    · apply a.inj
      funext i
      simpa only [Fin.append_left] using congrFun e (Fin.castAdd b.width i)
    apply b.inj
    funext i
    simpa only [Fin.append_right] using congrFun e (Fin.natAdd a.width i)

local infixr:68 " ⋄ " => pair

def bit : Format Bool := ⟨1,fun x _ => x,fun _ _ e => congrFun e 0⟩

def both (a : Format α) : Format (Bool → α) :=
  via (a ⋄ a) (fun m => (m false,m true)) (by
    intro m n h
    funext j
    cases j
    · exact congrArg Prod.fst h
    exact congrArg Prod.snd h)

def number (n : ℕ) : Format (Fin n) where
  width := Nat.clog 2 n
  put k i := k.val.testBit i.val
  inj := by
    intro x y h
    apply Fin.ext
    have e := congrArg Nat.ofBits h
    have m := Nat.le_pow_clog (b := 2) (by decide) n
    simpa only [Nat.ofBits_testBit,Nat.mod_eq_of_lt (x.isLt.trans_le m),
      Nat.mod_eq_of_lt (y.isLt.trans_le m)] using e

theorem unpack (n : ℕ) (x : Fin n) : Nat.ofBits ((number n).put x) = x.val := by
  change Nat.ofBits (fun i : Fin (Nat.clog 2 n) => x.val.testBit i.val) = _
  rw [Nat.ofBits_testBit,Nat.mod_eq_of_lt (x.isLt.trans_le (Nat.le_pow_clog (by decide) n))]

def kind : Format Kind := via (number 8)
  (fun x => ⟨x.strength,by cases x <;> first | decide | (rename_i j; cases j <;> decide)⟩)
  (fun _ _ h => ranking.1 (congrArg Fin.val h))

def address (s : Level) : Format (Address s) :=
  via (number (5*s.Q)) (fun x => ⟨(x.val+2*s.Q).toNat,by
    have h := x.property
    rw [Set.mem_Ico] at h
    omega⟩) (by
      intro x y e
      have a := congrArg Fin.val e
      have l := x.property
      have r := y.property
      rw [Set.mem_Ico] at l r
      dsimp only at a
      apply Subtype.ext
      omega)

def pin : Format Pin :=
  via (number (2*Twelve.reach+1)) (fun x => ⟨(x.val+Twelve.reach).toNat,by
    have h := x.property
    rw [Set.mem_Icc] at h
    omega⟩) (by
      intro x y e
      have a := congrArg Fin.val e
      have l := x.property
      have r := y.property
      rw [Set.mem_Icc] at l r
      dsimp only at a
      apply Subtype.ext
      omega)

def depth : Format Depth :=
  via (number (healSpan+1)) (fun x => ⟨x.val,Nat.lt_succ_of_le x.property.2⟩)
    (fun _ _ h => Subtype.ext (congrArg Fin.val h))

def timer (n : ℕ) : Format (Timer n) :=
  via (bit ⋄ number (n+1)) (fun d => (d.dying,d.wait))
    (by intro x y; cases x; cases y; simp)

def request : Format Seventeen.Request :=
  via (bit ⋄ number (Seventeen.creatingDelay+1)) (fun d => (d.on,d.wait))
    (by intro x y; cases x; cases y; simp)

def result : Format Control.Decision :=
  via (bit ⋄ both bit ⋄ bit) (fun d => (d.doomed,d.growing,d.color))
    (by intro x y; cases x; cases y; simp)

def head (s : Level) : Format (Head s) :=
  via (kind ⋄ address s ⋄ number s.U ⋄ bit ⋄ bit)
    (fun d => (d.kind,d.addr,d.age,d.color,d.doomed))
    (by intro x y; cases x; cases y; simp)

def cell (s : Level) : Format (Cell s) :=
  via (head s ⋄ both bit ⋄ both bit ⋄ number (5*s.Q+1) ⋄ bit ⋄
       number s.U ⋄ number (s.U+5*s.plan.R*s.Q) ⋄ pin)
    (fun d => (d.toHead,d.growing,d.creating,d.size,d.dominant,d.stageStart,d.stageEnd,d.frozen))
    (by intro x y; cases x; cases y; simp)

def watch : Format Control.Watch :=
  via (bit ⋄ both depth ⋄ both bit ⋄ timer p₁ ⋄ both kind ⋄ both request ⋄
       number (healSpan+1) ⋄ bit)
    (fun d => (d.tick,d.depth,d.dying,d.death,d.wish,d.req,d.healing,d.decaying))
    (by intro x y; cases x; cases y; simp)

/-- Group the adjacent counters in the tuple so the parallel
extractors have bounded depth. The bit stream is still in record
order, with the field and then the counting side for growDepth. -/
def localData : Format Control.Local :=
  via (watch ⋄ (number (Gap15.markDelay+1) ⋄ number (Control.releaseDelay+1) ⋄
      number (p₂+1) ⋄ number (p₁+1)) ⋄
      (both (both (number (Gap15.growDelay+1))) ⋄ number (p₁+1) ⋄
       number (coolTime+1) ⋄ number (128+1)) ⋄
      (bit ⋄ bit ⋄ both depth) ⋄ both (both depth) ⋄ both bit ⋄ result)
    (fun d => (d.toWatch,(d.markWait,d.release,d.slowWait,d.passive),
      (d.growWait,d.marchWait,d.thawWait,d.syncWait),(d.raise,d.dir,d.doomDepth),
      d.growDepth,d.approval,d.result))
    (by intro x y; cases x; cases y; simp [and_assoc])

def record (s : Level) : Format (D s) :=
  via (cell s ⋄ both (address s) ⋄ number (100*s.U+1) ⋄ localData)
    (fun d => (d.core.val,d.ends,d.residence,d.toLocal))
    (by
      intro x y h
      rcases x with ⟨a,⟨b,c⟩,d,k⟩
      rcases y with ⟨e,⟨f,g⟩,i,l⟩
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl,rfl,rfl⟩
      rfl)

def width (s : Level) := (record s).width
def code {s : Level} (d : D s) : Word (width s) := (record s).put d

/-- No two distinct deterministic records share an encoding.
This includes malformed vacant data. No classical enumeration. -/
theorem injective (s : Level) : Function.Injective (code (s := s)) := (record s).inj

end Gacs.Paper.Frontier.Binary
