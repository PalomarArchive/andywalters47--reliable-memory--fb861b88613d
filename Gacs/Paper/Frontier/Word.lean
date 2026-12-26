module

public import Gacs.Paper.Control.Step
public import Gacs.Paper.S20.Route

/-! The concrete physical rule for the implication to Strong.Target. Pack the finite control and the program tape with the color at a fixed bit. -/

@[expose] public section

namespace Gacs.Paper.Frontier

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

open Strong (Word Triple)
open Seven (MarkedRule Det Rand attach)
open Control (D S)
variable {s : Level} {k : ℕ}

/-- A physical bottom cell has no vacancy value. The
outer mark on a §10 history is added by the damage decoder. -/
abbrev Occupied (s : Level) := {d : D s // d.kind ≠ .vac}

def idle (s : Level) (b : Bool) : Occupied s :=
  let x : Cell s := {(Control.blankData s).core.val with kind := .latent, color := b}
  ⟨{Control.blankData s with core := ⟨x,trivial⟩,result := ⟨false,fun _ => false,b⟩},
    by change Kind.latent ≠ .vac; decide⟩

instance : Nonempty (Occupied s) := ⟨idle s false⟩

/-- The color bit and time-mark bit are physical fields. In
particular, changing those bits on a malformed word changes
the projections read by the local control, too. -/
def stamp (z : Occupied s) (color tick : Bool) : Occupied s :=
  let x : Cell s := {z.val.core.val with color := color}
  ⟨{z.val with core := ⟨x,z.val.core.property⟩, tick := tick},z.property⟩

@[simp] theorem stamp_back (z : Occupied s) :
    stamp z z.val.core.val.color z.val.tick = z := rfl

abbrev Pad (s : Level) (k : ℕ) := Occupied s × Word k

/-- Size is logarithmic in the finite number of controls and
working bits. This is an existence encoding. It supplies no
uniform-program or running-time bound for higher levels. -/
opaque widthBox (s : Level) (k : ℕ) :
    {n : ℕ // n = Nat.clog 2 (Fintype.card (Pad s k))} := ⟨_,rfl⟩

def width (s : Level) (k : ℕ) := (widthBox s k).val

def letters (s : Level) (k : ℕ) : Pad s k ↪ Word (width s k) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [show Fintype.card (Word (width s k)) = 2 ^ width s k by
      simp only [Word,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]]
    rw [width,(widthBox s k).property]
    exact Nat.le_pow_clog (by decide) _))

abbrev bits (s : Level) (k : ℕ) := width s k+2

def encode (z : Pad s k) : Word (bits s k) :=
  Fin.cons (α := fun _ => Bool) z.1.val.core.val.color (Fin.cons (α := fun _ => Bool) z.1.val.tick (letters s k z))

def parse (s : Level) (k : ℕ) (w : Word (bits s k)) : Pad s k :=
  let d := Function.invFun (letters s k) (Fin.tail (α := fun _ => Bool) (Fin.tail (α := fun _ => Bool) w))
  (stamp d.1 (w 0) (w (Fin.succ 0)), d.2)

/-- The machine receives back the whole deterministic
control record and the very same work tape. -/
@[simp] theorem round_trip (z : Pad s k) : parse s k (encode z) = z := by
  unfold parse encode
  rw [Fin.tail_cons,Fin.tail_cons,Function.leftInverse_invFun (letters s k).injective z,Fin.cons_zero,Fin.cons_succ,Fin.cons_zero]
  rfl

def colorField (s : Level) (k : ℕ) : Strong.Field (bits s k+1) 1 where
  nonempty := by decide
  pos _ := (0 : Fin (bits s k)).castSucc
  ordered := by intro i j l; omega

theorem read_color (w : Word (bits s k+1)) :
    Strong.read (colorField s k) w = fun _ => (parse s k (Det w)).1.val.core.val.color := rfl

end
end Gacs.Paper.Frontier
