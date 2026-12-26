module

public import Gacs.Paper.Uniform.Reader

/-! I → §§9.5–9.6. Read a source segment from any one of the
three original words. Its numeric value is zero above the last
available input bit, including the empty or reversed interval. -/

@[expose] public section

namespace Gacs.Paper.Uniform
open Nine
open Strong (Triple Word)
open Process
noncomputable section
variable {q m : ℕ} {p : Bits}

def sliceWord : Process (ℕ × ℕ × ℕ) ℕ :=
  let span : Process (ℕ × ℕ × ℕ) ℕ := Process.sub.fromPort (fun z => (z.2.1,z.1))
  let skipped : Process (ℕ × ℕ × ℕ) ℕ := Process.drop.fromPort (fun z => (z.1,z.2.2))
  (span.zip skipped).seq Process.take

theorem slice_run (a b : ℕ) (w : Word q) (e : q ≤ m) (ha : a ≤ m) (hb : b ≤ m) :
    sliceWord.Run m p (a,b,asNat (List.ofFn w)) (24*m+17) (asNat (bits w a b)) false := by
  let t := asNat (List.ofFn w)
  have wt : t < 2^m := word_fits _ (by rw [List.length_ofFn]; exact e)
  have d := (sub_run (p := p) b a (counter hb) (counter ha)).fromPort
    (A := ℕ × ℕ × ℕ) (fun z : Bool × Bool × Bool => (z.2.1,z.1))
    (x := (a,b,t)) (fun _ => rfl)
  have g := (drop_run (p := p) a t (counter ha) wt).fromPort
    (A := ℕ × ℕ × ℕ) (fun z : Bool × Bool × Bool => (z.1,z.2.2))
    (x := (a,b,t)) (fun _ => rfl)
  have l := (d.zip g).seq (take_low _ _ (counter (show b-a ≤ m by omega)))
  rw [bits,take_value,drop_value]
  exact l.bound (by omega)

namespace Reader
variable {P : Rules} {F : Params} {r : Triple q}

def chooseWord : Reader ℕ :=
  let l : Reader ℕ := constant (fun c => c.2.2.1)
  let o : Reader ℕ := constant (fun c => c.2.2.2.1)
  let t : Reader ℕ := constant (fun c => c.2.2.2.2)
  option (option t t) (option o l)

theorem which (j : Direction) :
    Reads chooseWord m p (context P F r) (direction.write j) 5
      (asNat (List.ofFn (cell r j))) := by
  have l := fixed (A := ℕ) (p := p) (m := m) (c := context P F r)
    (fun c => c.2.2.1) false (x := asNat (List.ofFn r.1)) (fun _ => rfl)
  have o := fixed (A := ℕ) (p := p) (m := m) (c := context P F r)
    (fun c => c.2.2.2.1) false (x := asNat (List.ofFn r.2.1)) (fun _ => rfl)
  have t := fixed (A := ℕ) (p := p) (m := m) (c := context P F r)
    (fun c => c.2.2.2.2) false (x := asNat (List.ofFn r.2.2)) (fun _ => rfl)
  cases j
  · exact (l.left _).left _
  · exact (o.right _).left _
  exact (t.left _).right _

def select : Process (ℕ × ℕ × ℕ) ℕ := sliceWord.fromPort (fun t => (t.2.1,t.2.2,t.1))

theorem select_run (w : Word q) (a b : ℕ) (e : q ≤ m) (ha : a ≤ m) (hb : b ≤ m) :
    select.Run m p (asNat (List.ofFn w),a,b) (24*m+17) (asNat (bits w a b)) false :=
  (slice_run _ _ _ e ha hb).fromPort _ (fun _ => rfl)

def fixedSlice := usingValue (sequence chooseWord (sequence getNumber getNumber)) select

theorem fixed_slice (j : Direction) (a : Segment) (e : q ≤ m)
    (ha : a.first ≤ m) (hb : a.past ≤ m) :
    Reads fixedSlice m p (context P F r) ((pair direction segment).write (j,a))
      (64*m+83) (asNat (bits (cell r j) a.first a.past)) := by
  have h := ((which (P := P) (p := p) (F := F) (m := m) (r := r) j).seq
    ((natural a.first _ _).seq (natural a.past _ _))).use
      (select_run (cell r j) _ _ e ha hb)
  have h₀ := Nat.log2_le_self a.first
  have h₁ := Nat.log2_le_self a.past
  exact h.bound (by omega)

end Reader
end
end Gacs.Paper.Uniform
