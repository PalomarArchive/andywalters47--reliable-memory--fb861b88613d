module

public import Gacs.Paper.Uniform.LiveSend

/-! I → F. Compute the optional received date, including
silence, without conflating it with date zero. Both the
actual old record and a proposed replacement may be absent. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live
open Twelve Template
open scoped Classical
noncomputable section

structure Date (m d : ℕ) (v : Sample → Option ℕ) where
  value : Sample → ℕ
  number : Form m d value
  seen : Flag m d (fun x => (v x).isSome)
  exact : ∀ x, v x = some (value x) ∨ v x = none

namespace Date
variable {m d e : ℕ} {a b : Sample → Option ℕ}

def widen (t : Date m d a) (h : d ≤ e := by decide) : Date m e a :=
  ⟨_,t.number.widen h,t.seen.widen h,t.exact⟩

def rename (t : Date m d a) (h : ∀ x, a x = b x) : Date m d b := (funext h) ▸ t

def absent : Date m (d+1) (fun _ => none) :=
  ⟨fun _ => 0,Form.const 0,Flag.bit false,fun _ => Or.inr rfl⟩

def unpack (u : Inlet m (d+1) (fun x => (Store.number x.s).optional) a) :
    Date m (d+9) a :=
  ⟨_,Inlet.number (n := fun x => Store.digits x.s)
    ((Names.shift m).widen (by omega)) u.get,
    u.active.widen (by omega),by intro x; cases h : a x <;> simp⟩

def choose {p : Sample → Prop} [DecidablePred p] (s : Test m d p)
    (t : Date m d a) (v : Date m d b) : Date m (d+2) (fun x => if p x then a x else b x) :=
  ⟨_,Form.choose (p := p) s t.number v.number,
    (Flag.choose (p := p) s t.seen v.seen).change (by intro x _; by_cases h : p x <;> simp [h]),
    fun x => by by_cases h : p x <;> simp only [h,↓reduceIte]; exact t.exact x; exact v.exact x⟩

def same (u : Date m (d+1) a) (v : Date m (d+1) b) :
    Flag m (d+9) (fun x => a x == b x) :=
  let c := Flag.beq u.seen v.seen
  let e := u.number.same v.number
  let h := Flag.either ((Flag.neg u.seen).widen (by omega)) e
  (Flag.both (c.widen (by omega)) h).widen (by omega : d+8 ≤ d+9) |>.change (by
    intro x _
    dsimp only
    rcases u.exact x with h|h <;> rcases v.exact x with l|l <;> rw [h,l] <;> rfl)

def pack (u : Date m (d+1) a) :
    Encoded m (d+6) (fun x => (Store.number x.s).optional) a :=
  let raw := Form.mod u.number ((Names.shift m).widen (by omega))
  let body := Form.add (Form.const 1) (Form.mul (Form.const 2) raw)
  (Form.choose (p := fun x => (a x).isSome = true)
    ((Flag.yes u.seen).widen (by omega)) body (Form.const 0)).change (by
      intro x _
      rcases u.exact x with h|h <;> simp [h,Digits.optional]
      rfl)

def fromAge {v : Sample → Letter} (q : Packet m d v) :
    Date m d (fun x => (v x).map Stamp.posted) :=
  ⟨_,q.tag.posted,Form.change q.seen (by simp),by
    intro x
    rcases q.exact x with h|h <;> simp [h]⟩

end Date
end
end Gacs.Paper.Uniform.Live
