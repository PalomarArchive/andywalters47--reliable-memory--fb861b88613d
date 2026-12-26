module

public import Gacs.Paper.Uniform.LiveCount

/-! I → F. A scalar stamp consists of three unbounded
numbers at a declared width and two flags. No unbounded
table is used for optional messages. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live
open Twelve Template
open scoped Classical
noncomputable section

structure Tag (m d : ℕ) (v : Sample → Stamp) where
  origin : Form m d (fun x => (v x).origin)
  target : Form m d (fun x => (v x).target)
  posted : Form m d (fun x => (v x).posted)
  flag : Flag m d (fun x => (v x).flag)
  adj : Flag m d (fun x => (v x).adj)

variable {m d e : ℕ} {u v : Sample → Stamp}

namespace Tag
open Digits
local infixr:65 " ⋄ " => Digits.both

def blank : Tag m (d+1) (fun _ => ⟨0,0,0,false,false⟩) :=
  ⟨Form.const 0,Form.const 0,Form.const 0,Flag.bit false,Flag.bit false⟩

def widen (a : Tag m d v) (h : d ≤ e := by decide) : Tag m e v :=
  ⟨a.origin.widen h,a.target.widen h,a.posted.widen h,a.flag.widen h,a.adj.widen h⟩

def choose {p : Sample → Prop} [DecidablePred p] (c : Test m d p)
    (a : Tag m d u) (b : Tag m d v) :
    Tag m (d+2) (fun x => if p x then u x else v x) :=
  ⟨(Form.choose (p := p) c a.origin b.origin).change (by intro t _; by_cases h : p t <;> simp [h]),
   (Form.choose (p := p) c a.target b.target).change (by intro t _; by_cases h : p t <;> simp [h]),
   (Form.choose (p := p) c a.posted b.posted).change (by intro t _; by_cases h : p t <;> simp [h]),
   (Flag.choose (p := p) c a.flag b.flag).change (by intro t _; by_cases h : p t <;> simp [h]),
   (Flag.choose (p := p) c a.adj b.adj).change (by intro t _; by_cases h : p t <;> simp [h])⟩

def pack (a : Tag m (d+1) v) : Encoded m (d+3) (fun x => Store.header x.s) v :=
  let s := (Names.shift m).widen (e := d+1) (by omega)
  let b := s.widen (e := d+2) (by omega)
  let t := Form.cons (a.flag.widen (e := d+2) (by omega)) (Form.const 2)
    (a.adj.widen (by omega))
  Form.cons (a.origin.mod s) b (Form.cons (a.target.mod s) b (Form.cons (a.posted.mod s) b t))

def unpack (a : Inlet m (d+1) (fun x => Store.header x.s) v) : Tag m (d+10) v := by
  let n (x : Sample) := Store.number x.s
  let z := a.map
    (B := fun x => n x ⋄ n x ⋄ n x ⋄ Digits.flag ⋄ Digits.flag)
    (b := fun x => ((v x).origin,(v x).target,(v x).posted,(v x).flag,(v x).adj))
    (fun _ t => (t.origin,t.target,t.posted,t.flag,t.adj))
    (fun _ _ => rfl) (fun _ => rfl)
  let e := Inlet.separate n (fun x => n x ⋄ n x ⋄ Digits.flag ⋄ Digits.flag)
    (fun x => (v x).origin) (fun x => ((v x).target,(v x).posted,(v x).flag,(v x).adj))
    ((Sizes.age m).widen (by omega)) z
  let f := Inlet.separate n (fun x => n x ⋄ Digits.flag ⋄ Digits.flag)
    (fun x => (v x).target) (fun x => ((v x).posted,(v x).flag,(v x).adj))
    ((Sizes.age m).widen (by omega)) e.2
  let g := Inlet.separate n (fun _ => Digits.flag ⋄ Digits.flag)
    (fun x => (v x).posted) (fun x => ((v x).flag,(v x).adj))
    ((Sizes.age m).widen (by omega)) f.2
  let h := Inlet.separate (fun _ => Digits.flag) (fun _ => Digits.flag)
    (fun x => (v x).flag) (fun x => (v x).adj)
    ((Sizes.bit m).widen (by omega)) g.2
  exact {
    origin := (e.1.number (n := fun x => Store.digits x.s)
      ((Names.shift m).widen (by omega))).widen (by omega)
    target := (f.1.number (n := fun x => Store.digits x.s)
      ((Names.shift m).widen (by omega))).widen (by omega)
    posted := (g.1.number (n := fun x => Store.digits x.s)
      ((Names.shift m).widen (by omega))).widen (by omega)
    flag := h.1.bit
    adj := h.2.bit }

end Tag

structure Packet (m d : ℕ) (a : Sample → Letter) where
  data : Sample → Stamp
  tag : Tag m d data
  seen : Flag m d (fun x => (a x).isSome)
  exact : ∀ x, a x = some (data x) ∨ a x = none

end
end Gacs.Paper.Uniform.Live
