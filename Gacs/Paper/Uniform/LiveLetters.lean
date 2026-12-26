module

public import Gacs.Paper.Uniform.LiveStamp

/-! I → F. Optional mail can be tested, selected, cleared,
stamped and re-emitted. The absence branch ignores every
bit of the unused body even for malformed old utility. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Packet
open Twelve Template
open scoped Classical
noncomputable section

variable {m d e : ℕ} {a b : Sample → Letter}
def widen (u : Packet m d a) (h : d ≤ e := by decide) : Packet m e a :=
  ⟨u.data,u.tag.widen h,u.seen.widen h,u.exact⟩

def rename (u : Packet m d a) (h : ∀ x, a x = b x) : Packet m d b :=
  (funext h) ▸ u

def absent : Packet m (d+1) (fun _ => none) :=
  ⟨_,Tag.blank,Flag.bit false,fun _ => Or.inr rfl⟩

def given {v : Sample → Stamp} (u : Tag m (d+1) v) :
    Packet m (d+1) (fun x => some (v x)) :=
  ⟨v,u,Flag.bit true,fun _ => Or.inl rfl⟩

def unpack (u : Inlet m (d+1) (fun x => (Store.header x.s).optional) a) :
    Packet m (d+17) a :=
  ⟨_,Tag.unpack u.get,u.active.widen (by omega),by
    intro x; cases h : a x <;> simp⟩

def pack (u : Packet m (d+1) a) :
    Encoded m (d+7) (fun x => (Store.header x.s).optional) a :=
  let body := Form.add (Form.const 1) ((Form.const 2).mul u.tag.pack)
  (Form.choose (p := fun x => (a x).isSome = true)
    ((Flag.yes u.seen).widen (by omega)) (body) (Form.const 0)).change (by
      intro x _
      rcases u.exact x with h|h <;> simp [h,Digits.optional])

def choose {p : Sample → Prop} [DecidablePred p] (c : Test m d p)
    (u : Packet m d a) (v : Packet m d b) :
    Packet m (d+2) (fun x => if p x then a x else b x) :=
  ⟨_,Tag.choose (p := p) c u.tag v.tag,
    (Flag.choose (p := p) c u.seen v.seen).change (by intro x _; by_cases h : p x <;> simp [h]),
    fun x => by by_cases h : p x <;> simp only [h,↓reduceIte]; exact u.exact x; exact v.exact x⟩

def map (u : Packet m d a) (f : Sample → Stamp → Stamp)
    (w : Tag m d (fun x => f x (u.data x))) :
    Packet m d (fun x => (a x).map (f x)) :=
  ⟨_,w,Form.change u.seen (by simp),by
    intro x
    rcases u.exact x with h|h <;> simp [h]⟩

def test (u : Packet m d a) (f : Sample → Stamp → Bool) (z : Sample → Bool)
    (yes : Flag m d (fun x => f x (u.data x))) (no : Flag m d z) :
    Flag m (d+2) (fun x => ((a x).map (f x)).getD (z x)) :=
  (Flag.choose (p := fun x => (a x).isSome = true)
    (Flag.yes u.seen) yes no).change (by
      intro x _
      rcases u.exact x with h|h <;> simp [h])

def any (u : Packet m (d+1) a) (f : Sample → Stamp → Bool)
    (yes : Flag m (d+1) (fun x => f x (u.data x))) :
    Flag m (d+3) (fun x => (a x).any (f x)) :=
  (u.test f (fun _ => false) yes (Flag.bit false)).change (by
    intro x _
    rcases u.exact x with h|h <;> simp [h])

end
end Gacs.Paper.Uniform.Live.Packet
