module

public import Gacs.Paper.Uniform.Writer
public import Gacs.Paper.Uniform.EvalPlaces

/-! I → 19.5. Address register, two lengths and a one-bit
answer in the high part of the exposed utility word. Always use
the previous address register, never an external lookup address. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template.Boot
open Nine Twelve Frontier
open scoped Classical
noncomputable section

variable (x : Sample)
def width := (Binary.address x.s).width
def cutoff (k : ℕ) := x.slots.utility - (1 + k * width x)
def mark (k : ℕ) := edge x.bottom x.slots k
def available := cutoff x 3
def ordinal := x.data.center.2.1.core.val.addr.val.toNat
def addr : Num 63 ordinal := (headIn none).addr.toNat

theorem chain : Binary.width x.s ≤ mark x 3 ∧ mark x 3 ≤ mark x 2 ∧
    mark x 2 ≤ mark x 1 ∧ mark x 1 ≤ mark x 0 ∧ mark x 0 ≤ x.trailer ∧
    x.trailer ≤ mark x 0 + 1 := by
  unfold mark edge Sample.trailer
  change Binary.width x.bottom.next ≤ _ ∧ _
  simp only [Sample.s]
  omega

def point (k : ℕ) (e : ∀ y : Sample, y.F[25+k]? = some (digits (mark y k))) :
    Place (fun y => mark y k) := Place.frame (25+k) e (by
  intro y
  apply le_trans _ (atUtility.room y)
  exact Nat.add_le_add_left (Nat.sub_le _ _) _)

def top : Place (fun y => mark y 0) := point 0 (fun _ => rfl)
def countEnd : Place (fun y => mark y 1) := point 1 (fun _ => rfl)
def prefixEnd : Place (fun y => mark y 2) := point 2 (fun _ => rfl)
def origin : Place (fun y => mark y 3) := point 3 (fun _ => rfl)

def cursor := asNat (bits x.triple.2.1 (mark x 3) (mark x 2))
def cursorCode : Num 1 cursor := fetch .center origin prefixEnd

def live := x.data.center.2.1.kind.live
def kind : Source := ⟨.center,⟨.literal 0,.literal 3⟩⟩
def guard : List Inequality := [([(-1,kind)],-2)]

private theorem firstThree : 3 ≤ Binary.width x.s := by
  simp only [Binary.width,Binary.record,Binary.cell,Binary.head,Binary.via,Binary.pair]
  have a : Binary.kind.width = 3 := by decide
  omega

theorem guard_legal : declared x.q x.F kind.field :=
  ⟨trivial,trivial,Nat.zero_le _,(firstThree x).trans (atControl.room x)⟩

private theorem loadBit {s : Level} (b : Bus s) (d : Strong.Word b.control)
    (a : Strong.Word b.aux) (r : Bool) (adj : Bool → Bool) (i : Fin b.control) :
    b.load d a r adj (Fin.castAdd b.tail (Fin.castAdd b.utility i)) = d i := by
  simp only [Bus.load,Bus.fields,Bus.tail,Fin.append_left]

private theorem rankWord :
    bits x.triple.2.1 0 3 = List.ofFn (Binary.kind.put x.data.center.2.1.kind) := by
  have h := firstThree x
  have z := h.trans (atControl.room x)
  have a : Binary.kind.width = 3 := by decide
  apply List.ext_getElem
  · rw [slice_size _ _ _ z,List.length_ofFn,a]
  intro i _ k
  rw [List.length_ofFn] at k
  have r : i < 3 := by omega
  have b : i < Binary.width x.s := r.trans_le h
  let d := x.data.center.2.1
  let u := x.slots.bus x.bottom
  let j : Fin u.control := ⟨i,b⟩
  have e : x.triple.2.1 (Fin.castAdd u.tail (Fin.castAdd u.utility j)) =
      Binary.code d j := by
    exact loadBit u (Binary.code d) x.data.center.2.2 x.data.center.1 x.data.adjacent j
  have f := (Eval.rank_bit d ⟨i,r⟩).choose_spec
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem,slice_bit _ _ _ z _ (by omega),List.getElem_ofFn]
  simp only [zero_add]
  exact congrArg some (e.trans f)

theorem rank : asNat (Nine.source x.triple kind) = x.data.center.2.1.kind.strength := by
  change asNat (bits x.triple.2.1 0 3) = _
  rw [rankWord,asNat_fn]
  exact numberOf_kind _

end
end Gacs.Paper.Uniform.Template.Boot
