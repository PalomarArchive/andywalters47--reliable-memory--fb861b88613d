module

public import Gacs.Paper.Uniform.Load

/-! I → §9.6. The rule cursor is the unread suffix of the literal
My-rules string. Each parser returns that suffix unchanged after
consuming the selected field. The other input register is always
the original context, not an accumulating write. -/

@[expose] public section

namespace Gacs.Paper.Uniform
open Nine
abbrev Reader (A : Type) [Layout A] := Process (ℕ × Process.Context) (ℕ × A)

namespace Reader
open Process
variable {A B : Type} [Layout A] [Layout B] {m n k : ℕ} {p a b : Bits} {c : Context}
  {x : A} {y : B} {f : Reader A} {g : Reader B} {r s : Bool}

/-- A reusable estimate for any following instructions including
the end-of-program bit. -/
def Reads (f : Reader A) (m : ℕ) (p : Bits) (c : Context) (a : Bits) (n : ℕ)
    (x : A) (r := false) :=
  ∀ t : Bits, (a ++ t).length ≤ m → f.Run m p (asNat (a ++ t),c) n (asNat t,x) r

theorem Reads.bound (h : Reads f m p c a n x r) (l : n ≤ k) : Reads f m p c a k x r :=
  fun t e => (h t e).bound l

def sequence (f : Reader A) (g : Reader B) : Reader (A × B) :=
  let u : Process (ℕ × Context) ((ℕ × Context) × A) :=
    f.save.port (fun z => ((z.1.1,z.2.2),z.1.2))
  (u.seq (g.retain A)).port (fun z => (z.1.1,z.2,z.1.2))

theorem Reads.seq (h : Reads f m p c a n x r) (l : Reads g m p c b k y s) :
    Reads (sequence f g) m p c (a ++ b) (n+1+k) (x,y) s := by
  intro t e
  rw [List.append_assoc] at e ⊢
  have u := (h (b ++ t) e).save.port (C := (ℕ × Context) × A)
    (fun z => ((z.1.1,z.2.2),z.1.2)) (z := ((asNat (b ++ t),c),x)) (fun _ => rfl)
  rw [List.length_append] at e
  exact (u.seq ((l t (by omega)).retain x)).port _ (fun _ => rfl)

/-- Execute a fragment on the decoded value, retaining the suffix. -/
def usingValue (f : Reader A) (a : Process A B) : Reader B :=
  f.seq (a.second ℕ)

theorem Reads.use (h : Reads f m p c a n x r) {u : Process A B}
    (l : u.Run m p x k y s) :
    Reads (usingValue f u) m p c a (n+1+k) y s :=
  fun t e => (h t e).seq (l.second _)

def paired (f : Reader A) : Reader (A × Context) :=
  f.save.port (fun z => (z.1.1,z.1.2,z.2.2))

theorem Reads.paired (h : Reads f m p c a n x r) :
    Reads (Reader.paired f) m p c a n (x,c) r :=
  fun t e => (h t e).save.port _ (fun _ => rfl)

def map (f : Reader A) (v : Col A → Col B) : Reader B :=
  f.port (fun z => (z.1,v z.2))

theorem Reads.map (h : Reads f m p c a n x r) (v : Col A → Col B)
    (e : ∀ i, v (digit x i) = digit y i) : Reads (Reader.map f v) m p c a n y r :=
  fun t l => (h t l).port _ (fun i => Prod.ext rfl (e i))

/-- A variant tag is read from the tape, then the selected
fragment continues immediately at the following bit. -/
def option (yes no : Reader A) : Reader A := (pop.retain Context).branch yes no

theorem Reads.left (h : Reads f m p c a n x r) (other : Reader A) :
    Reads (option other f) m p c (false::a) (2+n) x r := by
  intro t e
  rw [List.cons_append] at e ⊢
  have d := (next_bit (p := p) _ _ e).retain c
  rw [List.length_cons] at e
  exact d.no (h t (by omega)) _

theorem Reads.right (h : Reads f m p c a n x r) (other : Reader A) :
    Reads (option f other) m p c (true::a) (2+n) x r := by
  intro t e
  rw [List.cons_append] at e ⊢
  have d := (next_bit (p := p) _ _ e).retain c
  rw [List.length_cons] at e
  exact d.yes (h t (by omega)) _

def getNumber : Reader ℕ := readString.fromPort Prod.fst

theorem natural (d : ℕ) (p : Bits) (c : Context) :
    Reads getNumber m p c (number.write d) (20*(d.log2+1)+9) d :=
  fun t e => (read_number d t e).fromPort _ (fun _ => rfl)

def constant (v : Col Context → Col A) (b := false) : Reader A :=
  wire (fun z => (z.1,v z.2)) b

theorem fixed (v : Col Context → Col A) (b : Bool) (l : ∀ i, v (digit c i) = digit x i) :
    Reads (constant v b) m p c [] 1 x b :=
  fun _ _ => wires _ _ (fun i => Prod.ext rfl (l i))

end Reader
end Gacs.Paper.Uniform
