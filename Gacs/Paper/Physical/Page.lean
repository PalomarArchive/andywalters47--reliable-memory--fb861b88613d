module

public import Gacs.Paper.Uniform.LivePlan
public import Gacs.Paper.Uniform.LiveRoom
public import Gacs.Paper.Uniform.Interpret
public import Gacs.Paper.Uniform.Witness

/-! §§18–19 → physical bottom. A finite work tape, decoded before executing any controller or mail order. Only the external embedding is opaque. -/

@[expose] public section

namespace Gacs.Paper.Physical
open Eleven Twelve Frontier Gacs.Paper.Uniform Uniform.Live
open Strong (Word)
open scoped Classical
noncomputable section

variable {s : Level}

scoped instance : Fintype Gacs.Paper.Letter :=
  Fintype.ofEquiv (Strong.Word 2) Gacs.Paper.standard

abbrev Board := Fin 3 × Template.Eval.Lane → Bool
abbrev Cabinet := Nine.Full Uniform.device.work × Board × (Bool × Bool)
abbrev Bulk (s : Level) := Fin (s.P + Twenty.mailCount s) → Word (portion s.plan s.n)

def fixed := Nat.clog 2 (Fintype.card Cabinet)
def slots (s : Level) := Fabric.layout s (Store.reserve s.next fixed)

/-- Each variable-width field has a finite bound. This is the
fixed machine, panel and two transfer bits, followed by the
packed memory and the array of raw packets and mailboxes. -/
abbrev Page (s : Level) := Cabinet × Fin (2^Store.size s) × Bulk s

def silent (s : Level) : Page s :=
  ((Nine.wall _,fun _ => false,false,false),
    ⟨Store.store s {}, Store.fits _ _⟩,fun _ _ => false)

instance : Nonempty (Page s) := ⟨silent s⟩

def width (s : Level) := Nat.clog 2 (Fintype.card (Page s))
def pack (d : Page s) : Word (width s) :=
  fun i => ((Fintype.equivFin _ d).val).testBit i.val
def readPage (s : Level) (w : Word (width s)) : Page s :=
  (Fintype.equivFin _).symm ⟨Nat.ofBits w % Fintype.card (Page s),Nat.mod_lt _ Fintype.card_pos⟩

/-- Every field, including every wide bit, is exactly the
one from the last physical write. Arbitrary changed words
still decode to the same finite type. -/
theorem round_trip (d : Page s) : readPage s (pack d) = d := by
  have n := (Fintype.equivFin (Page s) d).isLt
  have w : Fintype.card (Page s) ≤ 2^width s := Nat.le_pow_clog (by decide) _
  apply (Fintype.equivFin (Page s)).injective
  rw [readPage,Equiv.apply_symm_apply]
  apply Fin.ext
  change Nat.ofBits (pack d) % Fintype.card (Page s) = _
  unfold pack
  rw [Nat.ofBits_testBit,Nat.mod_eq_of_lt (n.trans_le w),Nat.mod_eq_of_lt n]

def memory (t : Page s) : Memory :=
  Store.load s (fun r l => t.1.2.1 (r,l)) t.2.1.val

def cell (d : Control.S s) (t : Page s) : Live.Cell s Uniform.device.work :=
  ⟨d,memory t,t.1.1⟩

/-- The fixed panel comes straight from the old Page rather
than a possibly malformed high-register encoding. -/
theorem panel_read (t : Page s) (r : Fin 3) (l : Template.Eval.Lane) :
    (memory t).votes.localBits r l = t.1.2.1 (r,l) := rfl

end
end Gacs.Paper.Physical
