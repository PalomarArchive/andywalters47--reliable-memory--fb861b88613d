module

public import Gacs.Paper.Uniform.Widths

/-! I → Upper.emit. Pairs of directions use the order of
Binary.both on input and output. Each reconstruction and each
projection is assembled from the scalar operations. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template
open Nine Twelve Thirteen Fourteen Frontier
open Binary (Format)
open scoped Classical
noncomputable section
variable {α β : Sample → Type} {d : ℕ}

def split (A : ∀ x : Sample, Format (α x)) (B : ∀ x : Sample, Format (β x))
    (z : ∀ x : Sample, α x × β x) (n : Radix d A)
    (r : Block d (fun x => Binary.pair (A x) (B x)) z) :
    Block (d+1) A (fun x => (z x).1) × Block (d+1) B (fun x => (z x).2) :=
  ⟨Block.left A B z n r,Block.right A B z n r⟩

def combine (A : ∀ x : Sample, Format (α x)) (B : ∀ x : Sample, Format (β x))
    (z : ∀ x : Sample, α x × β x) (n : Radix d A)
    (l : Block d A (fun x => (z x).1)) (r : Block d B (fun x => (z x).2)) :
    Block (d+2) (fun x => Binary.pair (A x) (B x)) z :=
  Block.pair (A := A) (B := B) (a := fun x => (z x).1) (b := fun x => (z x).2)
    n (l.widen (Nat.le_succ _)) r

def separate (A : ∀ x : Sample, Format (α x)) (a : ∀ x : Sample, Bool → α x)
    (n : Radix d A) (r : Block d (fun x => Binary.both (A x)) a) (j : Bool) :
    Block (d+1) A (fun x => a x j) :=
  let t := split A A (fun x => (a x false,a x true)) n r
  match j with
  | false => t.1
  | true => t.2

def together (A : ∀ x : Sample, Format (α x)) (a : ∀ x : Sample, Bool → α x)
    (n : Radix d A) (r : ∀ j, Block d A (fun x => a x j)) :
    Block (d+2) (fun x => Binary.both (A x)) a :=
  combine A A (fun x => (a x false,a x true)) n (r false) (r true)

def same {f : Sample → ℕ} {e : ℕ} (k : Num d f) (_ : d ≤ e := by omega) :
    Num e f := by exact k.widen (by omega)

end
end Gacs.Paper.Uniform.Template
