module

public import Gacs.Paper.Uniform.LiveCleanFinish

/-! §19.5. A clean external observer. Search the finite upper
alphabet for a match to the simultaneous systematic information.
This observer has no access to a reference history or upper rule.
It does not implement in-machine decoding or damaged-code correction. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.Clean
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Repair Recover ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N k : ℕ}


def lookup {α β : Type} [Fintype α] (f : α → β) (y : β) : Option α :=
  (Finset.univ.filter (fun x => f x = y)).toList.head?

theorem lookup_left {α β : Type} [Fintype α] {f : α → β} (h : Function.Injective f) (a : α) :
    lookup f (f a) = some a := by
  have hits : Finset.univ.filter (fun x => f x = f a) = ({a} : Finset α) := by
    ext b
    simp [h.eq_iff]
  rw [lookup,hits,Finset.toList_singleton]
  rfl

def decode (room : Slot.boxes ≤ mailCount s) (l : Lower s) (x : ℤ) : Option (Letter s) :=
  lookup information (scan room l x)

theorem matchReading (room : Slot.boxes ≤ mailCount s) {l : Lower s} {x : ℤ} {a : Letter s}
    (h : scan room l x = information a) : decode room l x = some a := by
  rw [decode,h]
  exact lookup_left (separate _ _) _

theorem localDecode (room : Slot.boxes ≤ mailCount s) {l l' : Lower s}
    {y : Wave.Triple s} (fee : Funded v (task y)) (x : ℤ)
    (h : ∀ i : ℤ, Wave.inside s.next i → l (x+i) = l' (x+i)) :
    decode room l x = decode room l' x :=
  congrArg (lookup information) (localRead room fee x h)


end
end Gacs.Paper.Uniform.Live.Systematic.Clean
