module

public import Gacs.Paper.Uniform.LiveGlyph

/-! I → 19.5. A whole parameter list with self-delimiting
lengths and final sentinel. Each address tests all disjoint
item intervals. Append the short expression on the left so
the interpreter's simultaneous stack bound stays fixed. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk
open Nine Template
open scoped Classical
noncomputable section

theorem append (u v : Bits) (b i : ℕ) :
    (ink u b i).toNat + (ink v (u.length+b) i).toNat = (ink (u ++ v) b i).toNat := by
  unfold ink
  by_cases k : b ≤ i
  · rw [ite_eq_left k,ite_eq_left k]
    by_cases l : i-b < u.length
    · rw [List.getElem?_append_left l,ite_eq_right (by omega)]; simp
    rw [List.getElem?_append_right (by omega),List.getElem?_eq_none (by omega : u.length ≤ i-b),
      ite_eq_left (by omega),show i-b-u.length = i-(u.length+b) by omega]
    simp
  rw [ite_eq_right k,ite_eq_right (by omega),ite_eq_right k]; rfl

structure Printer (m : ℕ) (f : Sample → Params) where
  length : Form m 50 (fun t => (Process.directory (f t)).length)
  write {o i : Sample → ℕ} : Form m 50 o → Form m 68 i →
    Flag m 100 (fun t => ink (Process.directory (f t)) (o t) (i t))

namespace Printer
variable {m : ℕ} {f : Sample → ℕ} {g : Sample → Params}

def endMark : Printer m (fun _ => []) where
  length := Form.const 1
  write {o i} _ _ := (Flag.bit false).change (by
    intro t _
    simp only [Process.directory_nil,ink]
    cases i t-o t <;> simp)

theorem unroll (x : ℕ) (g : Params) :
    Process.directory (digits x :: g) = tile x ++ Process.directory g := rfl

def more (x : Form m 32 f) (xs : Printer m g) :
    Printer m (fun t => digits (f t)::g t) where
  length := ((tileWidth x).append xs.length).change (by
    intro t _
    rw [unroll,List.length_append,tile_size])
  write {o i} b k := ((bit x b k).append (xs.write ((tileWidth x).append b) k)).change (by
    intro t _
    dsimp only
    rw [unroll,← tile_size (f t)]
    exact append _ _ _ _)

end Printer
end
end Gacs.Paper.Uniform.Live.Desk
