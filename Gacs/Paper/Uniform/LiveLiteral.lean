module

public import Gacs.Paper.Uniform.Writer
public import Gacs.Paper.Uniform.LiveNames

/-! I → F. Literal terms for a tower with a fixed finite number
of mailboxes. Outside the size premises every term is still
defined and still uses only visible inputs. Only its equality
with the chosen schedule requires those size premises. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live
open Twelve Template
open scoped Classical
noncomputable section

/-- Fixed before choosing the radius. No code or observation
appears in these restrictions on the level parameters. -/
def Shape (m : ℕ) (x : Sample) :=
  Twenty.mailCount x.bottom = m ∧ Template.overhead x.s.next ≤ x.s.Q ∧
    Frontier.Binary.width x.s.next ≤ x.s.Q ∧ Store.wide x.s ≤ x.s.Q

/-- A term may specialize at a fixed mailbox count. -/
structure Form (m d : ℕ) (f : Sample → ℕ) where
  value : Sample → ℕ
  code : Num d (fun x => value x.blur)
  right : ∀ x, Shape m x → value x = f x

abbrev Flag (m d : ℕ) (f : Sample → Bool) := Form m d (fun x => (f x).toNat)
abbrev Test (m d : ℕ) (p : Sample → Prop) := Form m d (fun x => if p x then 1 else 0)

namespace Form
variable {m d e : ℕ} {f g : Sample → ℕ} {p : Sample → Prop}

def use (a : Num d (fun x => f x.blur)) : Form m d f :=
  ⟨f,a,fun _ _ => rfl⟩

def const (n : ℕ) : Form m (d+1) (fun _ => n) := use (Num.lit n)

def widen (a : Form m d f) (u : d ≤ e := by decide) : Form m e f :=
  ⟨a.value,a.code.widen u,a.right⟩

def change (a : Form m d f) (h : ∀ x, Shape m x → f x = g x) : Form m d g :=
  ⟨a.value,a.code,fun x u => (a.right x u).trans (h x u)⟩

def add (a : Form m d f) (b : Form m d g) : Form m (d+1) (fun x => f x + g x) :=
  ⟨fun x => a.value x + b.value x,a.code.add b.code,fun x h => by rw [a.right x h,b.right x h]⟩
def sub (a : Form m d f) (b : Form m d g) : Form m (d+1) (fun x => f x - g x) :=
  ⟨fun x => a.value x - b.value x,a.code.sub b.code,fun x h => by rw [a.right x h,b.right x h]⟩
def mul (a : Form m d f) (b : Form m d g) : Form m (d+1) (fun x => f x * g x) :=
  ⟨fun x => a.value x * b.value x,a.code.mul b.code,fun x h => by rw [a.right x h,b.right x h]⟩
def div (a : Form m d f) (b : Form m d g) : Form m (d+1) (fun x => f x / g x) :=
  ⟨fun x => a.value x / b.value x,a.code.div b.code,fun x h => by rw [a.right x h,b.right x h]⟩
def mod (a : Form m d f) (b : Form m d g) : Form m (d+1) (fun x => f x % g x) :=
  ⟨fun x => a.value x % b.value x,a.code.mod b.code,fun x h => by rw [a.right x h,b.right x h]⟩

def le (a : Form m d f) (b : Form m d g) : Test m (d+3) (fun x => f x ≤ g x) :=
  ⟨fun x => if a.value x ≤ b.value x then 1 else 0,(a.code.le b.code).rename (by
    intro x; split_ifs <;> simp_all),fun x h => by rw [a.right x h,b.right x h]; congr⟩

def lt (a : Form m d f) (b : Form m d g) : Test m (d+3) (fun x => f x < g x) :=
  ⟨fun x => if a.value x < b.value x then 1 else 0,(a.code.lt b.code).rename (by
    intro x; split_ifs <;> simp_all),fun x h => by rw [a.right x h,b.right x h]; congr⟩

def eq (a : Form m d f) (b : Form m d g) : Test m (d+4) (fun x => f x = g x) :=
  ⟨fun x => if a.value x = b.value x then 1 else 0,(a.code.eq b.code).rename (by
    intro x; split_ifs <;> simp_all),fun x h => by rw [a.right x h,b.right x h]; congr⟩

def choose [DecidablePred p] (c : Test m d p) (a : Form m d f) (b : Form m d g) :
    Form m (d+2) (fun x => if p x then f x else g x) :=
  ⟨fun x => if c.value x = 0 then b.value x else a.value x,Num.test c.code a.code b.code,
    fun x h => by rw [c.right x h,a.right x h,b.right x h]; by_cases q : p x <;> simp [q]⟩

end Form
end
end Gacs.Paper.Uniform.Live
