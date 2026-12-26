module

public import Gacs.Paper.Uniform.Products

/-! I → §9.6. Iterate over the *stored* list of terms, guards,
arguments or instructions. Every continuation tag is popped from
the literal stream. The number of iterations is not in the rule. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Reader
open Nine Process

abbrev State (A : Type) := (ℕ × Context) × A
abbrev Step (A : Type) [Layout A] := Process (State A) (State A)

variable {A B : Type} [Layout A] [Layout B] {m n k : ℕ} {p a b : Bits} {c : Context}
  {x y z : A} {v : B} {r s : Bool} {f : Step A} {u : Reader B} {g : Process (B × A) A}

def Acts (f : Step A) (m : ℕ) (p : Bits) (c : Context) (a : Bits) (n : ℕ) (x y : A) :=
  ∀ t : Bits, (a ++ t).length ≤ m →
    f.Run m p ((asNat (a ++ t),c),x) n ((asNat t,c),y) false

theorem Acts.bound (h : Acts f m p c a n x y) (l : n ≤ k) : Acts f m p c a k x y :=
  fun t e => (h t e).bound l

def update (u : Reader B) (g : Process (B × A) A) : Step A :=
  let a : Process (State A) ((ℕ × Context) × (B × A)) :=
    ((paired u).retain A).port (fun z => ((z.1.1,z.1.2.2),z.1.2.1,z.2))
  (a.seq (g.second (ℕ × Context))).seq (keep _)

theorem Reads.update (h : Reads u m p c a n v r) (e : g.Run m p (v,x) k y s) :
    Acts (Reader.update u g) m p c a (n+1+k+2) x y := by
  intro t l
  have v₀ := ((h.paired t l).retain x).port (C := (ℕ × Context) × (B × A))
    (fun z => ((z.1.1,z.1.2.2),z.1.2.1,z.2))
    (z := ((asNat t,c),v,x)) (fun _ => rfl)
  exact (v₀.seq (e.second _)).seq (keeps _ false)

def continueWith (f : Step A) : Step A :=
  ((pop.retain Context).retain A).branch (f.seq (keep _ true)) (keep _)

def each (f : Step A) : Step A := (continueWith f).loop

theorem stop (f : Step A) (x : A) : Acts (each f) m p c [false] 4 x x := by
  intro t e
  have z := ((next_bit (p := p) false t e).retain c).retain x
  exact (z.no (keeps _ false) _).last

theorem Acts.more (h : Acts f m p c a n x y) (l : Acts (each f) m p c b k y z) :
    Acts (each f) m p c (true::(a ++ b)) (n+5+k) x z := by
  intro t e
  rw [List.cons_append,List.append_assoc] at e ⊢
  have r := ((next_bit (p := p) true _ e).retain c).retain x
  rw [List.length_cons] at e
  have j := r.yes ((h _ (by omega)).seq (keeps _ true)) (keep _)
  rw [List.length_append] at e
  exact (j.more (l t (by omega))).bound (by omega)

/-- An action may use any fixed local initialization for the
auxiliary data. Its output retains the still unread suffix. -/
def starting (f : Step A) (zero : Col A) : Reader A :=
  (f.fromPort (A := ℕ × Context) (fun w => (w,zero))).port (fun w => (w.1.1,w.2))

theorem Acts.start (h : Acts f m p c a n x y) (z : Col A) (l : ∀ i, z = digit x i) :
    Reads (starting f z) m p c a n y := by
  intro t e
  have r := (h t e).fromPort (A := ℕ × Context) (fun w => (w,z))
    (x := (asNat (a ++ t),c)) (fun i => Prod.ext rfl (l i))
  exact r.port _ (fun _ => rfl)

end Gacs.Paper.Uniform.Reader
