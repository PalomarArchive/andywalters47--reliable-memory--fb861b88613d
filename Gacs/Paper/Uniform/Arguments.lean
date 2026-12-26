module

public import Gacs.Paper.Uniform.Tests

/-! I → §9.6. The elementary operations inspect at most three
operands. The interpreter still parses every additional source.
A missing operand has numeric value zero. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Reader
open Nine Process
open Strong (Triple)
noncomputable section
variable {q m : ℕ} {p : Bits} {P : Rules} {F : Params} {r : Triple q}

abbrev Slots := (Bool × Bool × Bool) × TripleReg

def values (xs : List Bits) : TripleReg := (value xs 0,value xs 1,value xs 2)

def slots (xs : List Bits) : Slots :=
  ((decide (0 < xs.length),decide (1 < xs.length),decide (2 < xs.length)),values xs)

def putSlot {α : Type} (x : α) (s : (Bool × Bool × Bool) × α × α × α) :=
  if !s.1.1 then ((true,false,false),x,s.2.2)
  else if !s.1.2.1 then ((true,true,false),s.2.1,x,s.2.2.2)
  else if !s.1.2.2 then ((true,true,true),s.2.1,s.2.2.1,x)
  else s

def fill : Process (ℕ × Slots) Slots := wire (fun z => putSlot z.1 z.2)

theorem slot_run (x : Bits) (xs : List Bits) :
    fill.Run m p (asNat x,slots xs) 1 (slots (xs ++ [x])) false := by
  apply wires
  intro i
  have h (u v w : Bits) (l : List Bits) :
      slots (u::v::w::l) = ((true,true,true),asNat u,asNat v,asNat w) := by
    simp [slots,values,value,arg]
  rcases xs with _ | ⟨a,_ | ⟨b,_ | ⟨c,xs⟩⟩⟩
  · rfl
  · rfl
  · rfl
  rw [List.cons_append,List.cons_append,List.cons_append,h,h]
  rfl

def getArgs := each (update field fill)

def sources (xs : List Source) (F : Params) (r : Triple q) :=
  xs.map (fun s => source r (operand F s))

def argCost (m : ℕ) (xs : List Source) := xs.length*(152*m+208)+4

theorem args_loop (xs : List Source) (h : Room m F r)
    (e : ∀ s ∈ xs, fitsSlice m F r s.field) (t : List Bits) :
    Acts getArgs m p (context P F r) (writeMany fieldArg xs) (argCost m xs)
      (slots t) (slots (t ++ sources xs F r)) := by
  induction xs generalizing t with
  | nil =>
    rw [show sources [] F r = [] by rfl,List.append_nil]
    simp only [argCost,List.length_nil,zero_mul,zero_add]
    exact stop _ _
  | cons s xs ih =>
    have l := field_run (P := P) (p := p) s h (e s (by simp))
    have u := l.update (slot_run _ t)
    have v := ih (fun a d => e a (List.mem_cons_of_mem s d)) (t ++ [source r (operand F s)])
    rw [List.append_assoc,List.singleton_append] at v
    apply (u.more v).bound
    simp only [argCost,List.length_cons,Nat.succ_mul]; omega

def blankSlots : Col Slots := ((false,false,false),false,false,false)
def arguments : Reader TripleReg := map (starting getArgs blankSlots) Prod.snd

theorem arguments_run (xs : List Source) (h : Room m F r)
    (e : ∀ s ∈ xs, fitsSlice m F r s.field) :
    Reads arguments m p (context P F r) ((many fieldArg).write xs) (argCost m xs)
      (values (sources xs F r)) := by
  have u := args_loop (P := P) (p := p) xs h e []
  have k : ∀ i, blankSlots = digit (slots []) i := by
    intro i
    have q : slots [] = ((false,false,false),0,0,0) := by decide
    rw [q]
    change _ = ((false,false,false),Nat.testBit 0 i,Nat.testBit 0 i,Nat.testBit 0 i)
    rw [Nat.zero_testBit]; rfl
  exact (u.start blankSlots k).map _ (fun _ => rfl)

theorem value_lt (xs : List Source) (F : Params) (r : Triple q) (i : ℕ) :
    value (sources xs F r) i < 2^q := by
  apply word_fits
  unfold arg sources
  rw [List.getElem?_map]
  cases xs[i]? with
  | none => exact Nat.zero_le _
  | some x =>
    simp only [Option.map_some,Option.getD_some,source,bits,List.length_take,
      List.length_drop,List.length_ofFn]
    omega

end
end Gacs.Paper.Uniform.Reader
