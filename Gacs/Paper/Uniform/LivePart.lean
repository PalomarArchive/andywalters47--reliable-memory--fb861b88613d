module

public import Gacs.Paper.Uniform.LiveRadix

/-! I → F. Extract and assemble the actual Digits formats.
Every variable-width split has a charged literal expression
for the matching power of two, including the packet orders. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live
open Twelve Template
open scoped Classical
noncomputable section

variable {α β : Type} {m d k : ℕ}
  {A : Sample → Digits α} {B : Sample → Digits β}
  {a : Sample → α} {b : Sample → β}

abbrev Power (m d : ℕ) {α : Type} (A : Sample → Digits α) :=
  Form m d (fun x => 2^(A x).size)
abbrev Encoded (m d : ℕ) {α : Type} (A : Sample → Digits α) (a : Sample → α) :=
  Form m d (fun x => (A x).put (a x))

def Power.add (s : Power m d A) (t : Power m d B) :
    Power m (d+1) (fun x => (A x).both (B x)) :=
  (s.mul t).change (by intro _ _; exact (pow_add _ _ _).symm)

def Encoded.pack (p : Power m d A) (u : Encoded m d A a) (v : Encoded m (d+1) B b) :
    Encoded m (d+1) (fun x => (A x).both (B x)) (fun x => (a x,b x)) :=
  Form.cons u p v

structure Inlet (m d : ℕ) {α : Type} (A : Sample → Digits α) (a : Sample → α) where
  raw : Sample → ℕ
  read : Form m d raw
  result : ∀ x, (A x).get (raw x) = a x

namespace Inlet

def widen (z : Inlet m d A a) (u : d ≤ k := by decide) : Inlet m k A a :=
  ⟨z.raw,z.read.widen u,z.result⟩

def map (z : Inlet m d A a) (f : Sample → α → β)
    (e : ∀ x v, (B x).get v = f x ((A x).get v))
    (g : ∀ x, f x (a x) = b x) : Inlet m d B b :=
  ⟨z.raw,z.read,fun x => by rw [e,z.result,g]⟩

variable {v : Sample → α × β}
def left (s : Power m d A) (z : Inlet m d (fun x => (A x).both (B x)) v) :
    Inlet m (d+1) A (fun x => (v x).1) :=
  ⟨_,z.read.mod s,fun x => congrArg Prod.fst (z.result x)⟩
def right (s : Power m d A) (z : Inlet m d (fun x => (A x).both (B x)) v) :
    Inlet m (d+1) B (fun x => (v x).2) :=
  ⟨_,z.read.div s,fun x => congrArg Prod.snd (z.result x)⟩

def pair {u : Sample → Bool → α} (s : Power m d A)
    (z : Inlet m d (fun x => (A x).pair) u) (j : Bool) :
    Inlet m (d+1) A (fun x => u x j) :=
  match j with
  | false => ⟨_,z.read.mod s,fun x => congrFun (z.result x) false⟩
  | true => ⟨_,z.read.div s,fun x => congrFun (z.result x) true⟩

def array {n : ℕ} {u : Sample → Fin n → α} (s : Power m d A)
    (z : Inlet m d (fun x => (A x).array n) u) (i : Fin n) :
    Inlet m (d+3) A (fun x => u x i) :=
  let shift := ((Form.power s i.val).change (g := fun x => 2^(i.val*(A x).size))
    (by intro x _; rw [Nat.mul_comm i.val,pow_mul]))
  ⟨_,((z.read.widen (Nat.le_succ _) |>.div shift).mod (s.widen (by omega))),
   fun x => congrFun (z.result x) i⟩

def bit {w : Sample → Bool} (z : Inlet m (d+1) (fun _ => Digits.flag) w) :
    Flag m (d+6) w :=
  (Test.flag (Form.eq (z.read.mod (Form.const 2)) (Form.const 1))).change
    (by intro x _; rw [← z.result x]; rfl)

def number {w n : Sample → ℕ} (p : Form m d (fun x => 2^n x))
    (z : Inlet m d (fun x => Digits.bits (n x)) w) : Form m (d+1) w :=
  (z.read.mod p).change (fun x _ => z.result x)

def active {u : Sample → Option α}
    (z : Inlet m (d+1) (fun x => (A x).optional) u) :
    Flag m (d+7) (fun x => (u x).isSome) :=
  (Flag.neg (Test.flag (Form.eq (z.read.mod (Form.const 2)) (Form.const 0)))).change (by
    intro x _
    dsimp only
    rw [← z.result x]
    simp [Digits.optional]
    split <;> simp_all)

def get {u : Sample → Option α}
    (z : Inlet m (d+1) (fun x => (A x).optional) u) :
    Inlet m (d+8) A (fun x => (u x).getD ((A x).get 0)) :=
  let lo := z.read.mod (Form.const 2)
  let g := lo.eq (Form.const 0)
  let q := z.read.div (Form.const 2)
  ⟨_,Form.choose (p := fun x => z.raw x % 2 = 0) g (Form.const 0)
    (q.widen (by omega)),fun x => by
    rw [← z.result x]
    simp only [Digits.optional,beq_iff_eq]
    split <;> rfl⟩

end Inlet
end
end Gacs.Paper.Uniform.Live
