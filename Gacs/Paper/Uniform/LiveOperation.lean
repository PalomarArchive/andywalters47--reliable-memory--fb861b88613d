module

public import Gacs.Paper.Uniform.LiveDuet

/-! I → F. Each ordinary gate has at most three old
operands. Repeating the first as the unused third makes
all operand range checks simultaneous without creating a
fresh read. The gate tag is the actual bus convention. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live
open Template
open scoped Classical
noncomputable section

def Act.opcode : Act → ℕ
  | .keep => 0
  | .fill b => 1+b.toNat
  | .copy _ => 3
  | .xor _ _ => 4
  | .and _ _ => 5
  | .vote _ _ _ => 6

def Act.pin (i : Fin 3) : Act → Ref
  | .keep | .fill _ => (none,0)
  | .copy a => a
  | .xor a b | .and a b => if i = 1 then b else a
  | .vote a b c => if i = 0 then a else if i = 1 then b else c

structure Operation (m d : ℕ) (v : Sample → Act) where
  code : Form m d (fun t => (v t).opcode)
  source : ∀ i, Link m d (fun t => (v t).pin i)

namespace Operation
variable {m d e : ℕ} {v u : Sample → Act} {x y z : Sample → Ref}

def widen (a : Operation m d u) (h : d ≤ e := by decide) : Operation m e u :=
  ⟨a.code.widen h,fun i => (a.source i).widen h⟩

def rename (x : Operation m d u) (h : ∀ t, Shape m t → u t = v t) :
    Operation m d v := by
  refine ⟨x.code.change (by intro t k; rw [h t k]),fun i => ?_⟩
  let a := x.source i
  exact ⟨a.peer.change (by intro t k; dsimp only; rw [h t k]),
    a.direction.change (by intro t k; dsimp only; rw [h t k]),
    a.index.change (by intro t k; rw [h t k])⟩

def choose {p : Sample → Prop} [DecidablePred p] (c : Test m d p)
    (a : Operation m d u) (b : Operation m d v) :
    Operation m (d+2) (fun x => if p x then u x else v x) :=
  ⟨Form.branch c Act.opcode a.code b.code,fun i =>
    (Link.choose c (a.source i) (b.source i)).rename
      (by intro t; by_cases h : p t <;> simp [h])⟩

def fixed (k : Act) : Operation m (d+1) (fun _ => k) :=
  ⟨Form.const k.opcode,fun i => Link.fixed (k.pin i)⟩

def copy (a : Link m (d+1) x) : Operation m (d+1) (fun t => .copy (x t)) :=
  ⟨Form.const 3,fun _ => a⟩

def xor (a : Link m (d+1) x) (b : Link m (d+1) y) :
    Operation m (d+1) (fun t => .xor (x t) (y t)) :=
  ⟨Form.const 4,fun i => by
    by_cases h : i = 1
    · exact b.rename (by simp [Act.pin,h])
    exact a.rename (by simp [Act.pin,h])⟩

def and (a : Link m (d+1) x) (b : Link m (d+1) y) :
    Operation m (d+1) (fun t => .and (x t) (y t)) :=
  ⟨Form.const 5,fun i => by
    by_cases h : i = 1
    · exact b.rename (by simp [Act.pin,h])
    exact a.rename (by simp [Act.pin,h])⟩

def vote (a : Link m (d+1) x) (b : Link m (d+1) y) (c : Link m (d+1) z) :
    Operation m (d+1) (fun t => .vote (x t) (y t) (z t)) :=
  ⟨Form.const 6,fun i => by
    by_cases h : i = 0
    · exact a.rename (by simp [Act.pin,h])
    by_cases k : i = 1
    · exact b.rename (by simp [Act.pin,k])
    exact c.rename (by simp [Act.pin,h,k])⟩

end Operation
end
end Gacs.Paper.Uniform.Live
