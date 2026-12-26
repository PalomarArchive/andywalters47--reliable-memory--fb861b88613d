module

public import Gacs.Paper.Uniform.Index

/-! I → the fixed §9.2 evaluator. A register has one bit at each
interior work site. An instruction streams a single carry across
the columns of the register bank. The return pass is included in
the time regardless of which direction performs useful work. -/

@[expose] public section

namespace Gacs.Paper.Uniform
open Nine
variable {γ σ : Type}

structure Op (γ : Type) where
  back : Bool
  start : Bool
  read : Bool → Letter → γ → Visit Bool γ

/-- There is a fixed amount of control in the scanner and in every
column. The program counter is part of the travelling state. -/
structure Sequencer (σ γ : Type) where
  start : σ
  blank : γ
  op : σ → Op γ
  jump : σ → Bool → σ
  code : Store (γ × Option (Bool × σ × Bool))

/-- A logical register operation is witnessed by one carry bit at
each column, including both endpoint values. -/
def streams (m : ℕ) (p : Bits) (u : Op γ) (w w' : ℕ → γ)
    (o : ℕ → Letter) (result : Bool) :=
  ∃ c : ℕ → Bool, c 0 = u.start ∧ c m = result ∧
    ∀ j < m, let i := Scan.bitPos m u.back j
      u.read (c j) (Scan.sourceAt p ((i:ℤ)+1)) (w i) = ⟨c (j+1),w' i,o i⟩

namespace Sequencer
open Scan
variable (f : Sequencer σ γ)

def beginAt (u : σ) := (u,(f.op u).start)

def run : Scan (σ × Bool) γ where
  start := f.beginAt f.start
  blank := f.blank
  visit d r i g :=
    if d = (f.op r.1).back then
      let v := (f.op r.1).read r.2 i g
      ⟨(r.1,v.next),v.work,v.answer⟩
    else ⟨r,g,.star⟩
  turn d r := if d then f.beginAt (f.jump r.1 r.2) else r
  store := f.code

def means (m : ℕ) (r : Record (σ × Bool) γ) (u : σ) (w : ℕ → γ) (o : ℕ → Letter) :=
  r.dir = false ∧ r.state = f.beginAt u ∧ represents m r.page w o

variable {m : ℕ} {p : Bits} {u : σ} {flag : Bool}
    {a : Page γ} {w w' : ℕ → γ} {o b : ℕ → Letter} {d : Bool}

private theorem acting (h : represents m a w o)
    (e : streams m p (f.op u) w w' b flag) (z : d = (f.op u).back) :
    f.run.finish p (m+1) d (f.beginAt u) a = f.run.turn d (u,flag) ∧
    represents m (f.run.pass p (m+1) d (f.beginAt u) a) w' (fun i => keep (o i) (b i)) := by
  obtain ⟨c,k,l,hc⟩ := e
  subst d
  have t := f.run.columns (p := p) (back := (f.op u).back) (state := fun j => (u,c j))
    (b := b) (w' := w') h (fun j r => by
      simp only [run,ite_true,hc j r])
  simpa only [k,l,beginAt] using t

private theorem returning (h : represents m a w o) (z : d ≠ (f.op u).back)
    (flag : Bool) (p : Bits) :
    f.run.finish p (m+1) d (u,flag) a = f.run.turn d (u,flag) ∧
    represents m (f.run.pass p (m+1) d (u,flag) a) w o := by
  have t := f.run.columns (p := p) (back := d) (state := fun _ => (u,flag))
    (b := fun _ => .star) (w' := w) h (fun j r => by
      simp only [run,ite_eq_right z])
  have k : (fun i => keep (o i) .star) = o := by
    funext i
    simp [keep]; exact Eq.symm
  exact k ▸ t

/-- Two traversals perform one instruction, taking the exit
selected by the carry bit from its last column. -/
theorem one {r : Record (σ × Bool) γ} (h : f.means m r u w o)
    (e : streams m p (f.op u) w w' b flag) :
    f.means m (f.run.cycle p (m+1) (f.run.cycle p (m+1) r)) (f.jump u flag) w'
      (fun i => keep (o i) (b i)) := by
  rcases r with ⟨d,z,a⟩
  obtain ⟨rfl,rfl,v⟩ := h
  cases eq : (f.op u).back with
  | false =>
    obtain ⟨j,k⟩ := f.acting v e eq.symm
    obtain ⟨l,m⟩ := f.returning k (u := u) (d := true) (by simp [eq]) flag p
    simp only [means,cycle,Bool.not_false,Bool.not_true,j]
    exact ⟨trivial,l,m⟩
  | true =>
    obtain ⟨j,k⟩ := f.returning v (u := u) (d := false) (by simp [eq]) (f.op u).start p
    obtain ⟨l,m⟩ := f.acting k e eq.symm
    simp only [means,cycle,Bool.not_false,Bool.not_true,beginAt,j]
    exact ⟨trivial,l,m⟩

end Sequencer
end Gacs.Paper.Uniform
