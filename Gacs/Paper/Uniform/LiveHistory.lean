module

public import Gacs.Paper.Uniform.LiveDates

/-! I → F. Both held snapshots are read from, and written
to, separate old scalar slots. Unheard is an explicit state. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live
open Twelve Template
open scoped Classical
noncomputable section

structure Snapshot (m d : ℕ) (v : Sample → Heard) where
  age : Live.Date m d (fun x => (v x).age)
  adj : Flag m d (fun x => (v x).adj)
  doomed : Flag m d (fun x => (v x).doomed)
  newborn : Flag m d (fun x => (v x).newborn)
  atAge : Form m d (fun x => (v x).atAge)

namespace Snapshot
open Digits
local infixr:65 " ⋄ " => Digits.both
variable {m d e : ℕ} {a b : Sample → Heard}

def widen (p : Snapshot m d a) (h : d ≤ e := by decide) : Snapshot m e a :=
  ⟨p.age.widen h,p.adj.widen h,p.doomed.widen h,p.newborn.widen h,p.atAge.widen h⟩

def blank : Snapshot m (d+1) (fun _ => {}) :=
  ⟨Live.Date.absent,Flag.bit false,Flag.bit false,Flag.bit false,Form.const 0⟩

def choose {p : Sample → Prop} [DecidablePred p] (s : Test m d p)
    (t : Snapshot m d a) (v : Snapshot m d b) :
    Snapshot m (d+2) (fun x => if p x then a x else b x) :=
  ⟨(Live.Date.choose (p := p) s t.age v.age).rename (by intro x; by_cases h : p x <;> simp [h]),
   (Flag.choose (p := p) s t.adj v.adj).change (by intro x _; by_cases h : p x <;> simp [h]),
   (Flag.choose (p := p) s t.doomed v.doomed).change (by intro x _; by_cases h : p x <;> simp [h]),
   (Flag.choose (p := p) s t.newborn v.newborn).change (by intro x _; by_cases h : p x <;> simp [h]),
   (Form.choose (p := p) s t.atAge v.atAge).change (by intro x _; by_cases h : p x <;> simp [h])⟩

def read (q : Inlet m 43 (fun x => Store.heard x.s) a) : Snapshot m 52 a := by
  let n (x : Sample) := Store.number x.s
  let t := q.map (B := fun x => (n x).optional ⋄ flag ⋄ flag ⋄ flag ⋄ n x)
    (b := fun x => ((a x).age,(a x).adj,(a x).doomed,(a x).newborn,(a x).atAge))
    (fun _ u => (u.age,u.adj,u.doomed,u.newborn,u.atAge))
    (fun _ _ => rfl) (fun _ => rfl)
  let s : Power m 43 (fun x => (n x).optional) :=
    ((Form.const 2).mul (Names.shift m) |>.widen).change
      (by intro _ _; exact (pow_add 2 1 _).symm)
  let t₁ := Inlet.separate (fun x => (n x).optional) (fun x => flag ⋄ flag ⋄ flag ⋄ n x)
    (fun x => (a x).age) (fun x => ((a x).adj,(a x).doomed,(a x).newborn,(a x).atAge)) s t
  let t₂ := Inlet.separate (fun _ => flag) (fun x => flag ⋄ flag ⋄ n x)
    (fun x => (a x).adj) (fun x => ((a x).doomed,(a x).newborn,(a x).atAge))
    ((Sizes.bit m).widen (e := 44)) t₁.2
  let t₃ := Inlet.separate (fun _ => flag) (fun x => flag ⋄ n x)
    (fun x => (a x).doomed) (fun x => ((a x).newborn,(a x).atAge))
    ((Sizes.bit m).widen (e := 45)) t₂.2
  let t₄ := Inlet.separate (fun _ => flag) n
    (fun x => (a x).newborn) (fun x => (a x).atAge)
    ((Sizes.bit m).widen (e := 46)) t₃.2
  exact ⟨Live.Date.unpack t₁.1,t₂.1.bit.widen,t₃.1.bit.widen,t₄.1.bit,
    (Inlet.number (n := fun x => Store.digits x.s) (Names.shift m).widen t₄.2).widen⟩

def save (p : Snapshot m 180 a) : Encoded m 186 (fun x => Store.heard x.s) a := by
  let s := (Names.shift m).widen (e := 180)
  let z : Power m 185 (fun x => (Store.number x.s).optional) :=
    ((Form.const 2).mul s |>.widen).change (by intro _ _; exact (pow_add 2 1 _).symm)
  let t := (Form.const (m := m) 2).widen (e := 185) (d := 1)
  exact Form.cons p.age.pack z
    (Form.cons p.adj.widen t (Form.cons p.doomed.widen t
      (Form.cons p.newborn.widen t (p.atAge.mod s).widen)))

end Snapshot
end
end Gacs.Paper.Uniform.Live
