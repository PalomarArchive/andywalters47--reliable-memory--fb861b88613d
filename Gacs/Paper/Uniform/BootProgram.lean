module

public import Gacs.Paper.Uniform.BootPlaces
public import Gacs.Paper.Uniform.BootLength

/-! I → 19.5. Four leading, independently guarded writes.
The address is the old center's ordinary colony coordinate.
Each Param reads the address prepared by a preceding write.
The complete rules contain their true serialized size,
not a quoted body or a level-dependent transition table. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template.Boot
open Nine Twelve Frontier
open scoped Classical
noncomputable section

def answer (n : ℕ) : Instruction :=
  ⟨guard,area top atUtility,.param 0 (1+p n),[⟨.center,area origin prefixEnd⟩]⟩
def measure (n : ℕ) : Instruction :=
  ⟨guard,area countEnd top,.literal n,[]⟩
def prefixLen (n : ℕ) : Instruction :=
  ⟨guard,area prefixEnd countEnd,.literal (p n),[]⟩
def register : Instruction :=
  ⟨guard,area origin prefixEnd,.lets addr.term.code,[]⟩

variable (w : Rows)
def make (n : ℕ) : Rules := answer n :: measure n :: prefixLen n :: register :: w.code

private theorem cons (i : Instruction) (u : Rules) :
    (Nine.rules.write (i::u)).length =
      1 + (Nine.instruction.write i).length + (Nine.rules.write u).length := by
  change (true :: (Nine.instruction.write i ++ Nine.rules.write u)).length = _
  rw [List.length_cons,List.length_append]; omega

def weight (a : Slice) (args : List Source) :=
  ((many inequality).write guard).length + (slice.write a).length +
    ((many fieldArg).write args).length

private theorem instruction (a : Slice) (o : Operation) (args : List Source) :
    (Nine.instruction.write ⟨guard,a,o,args⟩).length =
      weight a args + (operation.write o).length := by
  change (((many inequality).write guard) ++
    (slice.write a ++ (operation.write o ++ (many fieldArg).write args))).length = _
  simp only [List.length_append,weight]
  omega

private theorem literal (n : ℕ) : (operation.write (.literal n)).length = 2+p n := by
  change (true :: false :: number.write n).length = _
  rw [List.length_cons,List.length_cons,prefix_size]; omega

private theorem parameter (n : ℕ) :
    (operation.write (.param 0 n)).length = 3+p 0+p n := by
  change (true :: true :: false :: (number.write 0 ++ number.write n)).length = _
  simp only [List.length_cons,List.length_append,prefix_size]
  omega

def overhead := 3 + weight (area top atUtility) [⟨.center,area origin prefixEnd⟩] +
    weight (area countEnd top) [] + weight (area prefixEnd countEnd) [] +
    (3+p 0) + 2 + 2 + (Nine.rules.write (register :: w.code)).length

theorem charged (n : ℕ) : (Nine.rules.write (make w n)).length = cost (overhead w) n := by
  rw [make,cons,cons,cons]
  simp only [answer,measure,prefixLen,instruction,literal,parameter,cost,overhead]
  omega

def length := fixed (overhead w)
def rules := make w (length w)

/-- Exact fixed point for the actual serializer, including
the four metadata instructions and their own operands. -/
theorem reflects : (Nine.rules.write (rules w)).length = length w :=
  (charged w _).trans (exact_cost _)

theorem startup : (Process.startText (rules w)).length = p (length w) := by
  rw [Process.startText,reflects,prefix_size]

end
end Gacs.Paper.Uniform.Template.Boot
