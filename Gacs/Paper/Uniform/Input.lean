module

public import Gacs.Paper.Uniform.Packed

/-! I → Upper.emit. Direct slice reads of the narrow bus. The
upper control block includes all recorded fields, even on a
malformed vacancy. Rand and the two adjacency bits are in the
trailer. Hidden neighbors are handled by the rule, not here. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template
open Nine Twelve Frontier
open Strong (Word)
open scoped Classical
noncomputable section

structure Place (f : Sample → ℕ) where
  endpoint : Endpoint
  room : ∀ x : Sample, f x ≤ x.q
  yes : ∀ x : Sample, Reader.available x.q x.F endpoint
  read : ∀ x : Sample, resolve x.F endpoint = .literal (f x)
  top : ∀ x : Sample, high x.F endpoint = f x

variable {a b : Sample → ℕ}

def Place.frame (i : ℕ) (e : ∀ x : Sample, x.F[i]? = some (digits (a x)))
    (h : ∀ x : Sample, a x ≤ x.q) : Place a where
  endpoint := .frame i
  room := h
  yes x := (List.getElem?_eq_some_iff.mp (e x)).choose
  read x := by simp [resolve,e,digits_value]
  top x := by simp [high,e,digits_value]

def atZero : Place (fun _ => 0) := ⟨.literal 0,fun _ => Nat.zero_le _,fun _ => trivial,
  fun _ => rfl,fun _ => rfl⟩

def atEnd : Place (fun x => x.q) := Place.frame 0 (fun _ => rfl) (fun _ => le_rfl)
def atControl : Place (fun x => Binary.width x.s) := Place.frame 1 (fun _ => rfl)
  (by intro x; change _ ≤ Binary.width x.s + _ + _; omega)

abbrev Sample.trailer (x : Sample) := Binary.width x.s + x.slots.utility
abbrev Sample.order (x : Sample) := x.trailer + (x.slots.bus x.bottom).portBits

theorem narrow_room (x : Sample) : x.order+2 ≤ x.q ∧ x.trailer+3 ≤ x.order := by
  change x.trailer + 3 + 2 ≤
    x.trailer + (3 + (2 + _ + _)) ∧ x.trailer+3 ≤ x.trailer + 3
  omega

def atUtility : Place Sample.trailer := Place.frame 2 (fun _ => rfl)
  (by intro x; have := narrow_room x; omega)
def atAdjL : Place (fun x => x.trailer+1) := Place.frame 3 (fun _ => rfl)
  (by intro x; have := narrow_room x; omega)
def atAdjR : Place (fun x => x.trailer+2) := Place.frame 4 (fun _ => rfl)
  (by intro x; have := narrow_room x; omega)
def atOrder : Place Sample.order := Place.frame 6 (fun _ => rfl)
  (by intro x; have := narrow_room x; omega)
def atHigh : Place (fun x => x.order+1) := Place.frame 7 (fun _ => rfl)
  (by intro x; have := narrow_room x; omega)
def atIndex : Place (fun x => x.order+2) := Place.frame 8 (fun _ => rfl)
  (by intro x; have := narrow_room x; omega)

def area (l : Place a) (r : Place b) : Slice := ⟨l.endpoint,r.endpoint⟩

theorem area_good (l : Place a) (r : Place b) (x : Sample) :
    declared x.q x.F (area l r) :=
  ⟨l.yes x,r.yes x,(l.top x).le.trans (l.room x),(r.top x).le.trans (r.room x)⟩

theorem located (l : Place a) (r : Place b) (x : Sample) :
    locate x.F (area l r) = ⟨.literal (a x),.literal (b x)⟩ := by
  rw [locate,area]; simp only [l.read,r.read]

def fetch (j : Direction) (l : Place a) (r : Place b) :
    Num 1 (fun x => asNat (bits (Nine.cell x.triple j) (a x) (b x))) :=
  (Num.field ⟨j,area l r⟩ (area_good l r)).rename (by
    intro x; rw [operand]; simp only [located]; rfl)

def part (j : Direction) (x : Sample) : Control.S x.s :=
  match j with
  | .left => x.old.side false
  | .center => x.old.center
  | .right => x.old.side true

private theorem load_bits {s : Level} (b : Bus s) (d : Word b.control)
    (a : Word b.aux) (r : Bool) (adj : Bool → Bool) (i : Fin b.control) :
    b.load d a r adj (Fin.castAdd b.tail (Fin.castAdd b.utility i)) = d i := by
  simp only [Bus.load,Bus.fields,Bus.tail,Fin.append_left]

private theorem loaded (x : Sample) (j : Direction) (i : Fin (Binary.width x.s)) :
    Nine.cell x.triple j ⟨i.val,lt_of_lt_of_le i.isLt (atControl.room x)⟩ =
      Binary.code (part j x).2 i := by
  let b := x.slots.bus x.bottom
  change Nine.cell x.triple j (Fin.castAdd b.tail (Fin.castAdd b.utility i)) = _
  cases j <;> exact load_bits b _ _ _ _ i

def control (j : Direction) :
    Block 1 (fun x => Binary.record x.s) (fun x => (part j x).2) :=
  (fetch j atZero atControl).rename (by
    intro x
    have e : bits (Nine.cell x.triple j) 0 (Binary.width x.s) =
        List.ofFn (Binary.code (part j x).2) := by
      apply List.ext_getElem
      · rw [slice_size _ _ _ (atControl.room x),List.length_ofFn,Nat.sub_zero]
      intro n _ hn
      rw [List.length_ofFn] at hn
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem, slice_bit _ _ _ (atControl.room x) _ (by omega),
        List.getElem_ofFn]
      simpa only [zero_add] using congrArg some (loaded x j ⟨n,hn⟩)
    rw [e,asNat_fn]; rfl)

def port {v : Sample → Bool} (l : Place a) (r : Place b)
    (n : ∀ x, b x = a x+1) (h : ∀ x (e : a x < x.q), x.triple.2.1 ⟨a x,e⟩ = v x) :
    Bit 1 v :=
  (fetch .center l r).rename (by
    intro x
    have k := r.room x
    have t := n x
    have e : bits (Nine.cell x.triple .center) (a x) (b x) = [v x] := by
      apply List.ext_getElem
      · rw [slice_size _ _ _ k,List.length_singleton]; omega
      intro i _ li
      have z : i = 0 := by simpa using li
      subst i
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem,slice_bit _ _ _ k _ (by omega)]
      exact congrArg some (h x (by omega))
    rw [e]; cases v x <;> decide)

private theorem load_ports {s : Level} (b : Bus s) (d : Word b.control)
    (a : Word b.aux) (r : Bool) (adj : Bool → Bool) (j : Fin 3) :
    b.load d a r adj (Fin.natAdd (b.control+b.utility)
      (Fin.castAdd b.orderBits j)) =
      (![r,adj false,adj true] : Fin 3 → Bool) j := by
  simp only [Bus.load,Bus.fields,Bus.ports,Bus.tail,Bus.portBits,Fin.append_right,Fin.append_left]

theorem portsAt (x : Sample) (j : Fin 3) :
    x.triple.2.1 ⟨x.trailer+j.val,by have := narrow_room x; omega⟩ =
      (![x.old.center.1,x.old.adjacent false,x.old.adjacent true] : Fin 3 → Bool) j := by
  let b := x.slots.bus x.bottom
  change x.triple.2.1 (Fin.natAdd x.trailer
    (Fin.castAdd b.orderBits j)) = _
  exact load_ports b _ _ _ _ j

def entropy : Bit 1 (fun x => x.old.center.1) :=
  port atUtility atAdjL (fun _ => rfl) (fun x _ => portsAt x 0)

def adjacency (j : Bool) : Bit 1 (fun x => x.old.adjacent j) :=
  match j with
  | false => port atAdjL atAdjR (fun _ => rfl) (fun x _ => portsAt x 1)
  | true => port atAdjR atOrder (fun _ => rfl) (fun x _ => portsAt x 2)

end
end Gacs.Paper.Uniform.Template
