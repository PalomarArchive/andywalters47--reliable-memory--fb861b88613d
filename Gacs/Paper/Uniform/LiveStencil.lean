module

public import Gacs.Paper.Uniform.LiveProgram

/-! I → F. The direct local assignments before Carry never
replace a peer, make a post, or install an explicit identity.
Consequently the effect on an arbitrary prior order is exactly
the effect on a blank one patched over the existing work. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live
open Template
open scoped Classical
noncomputable section

def patch (o p : Orders) : Orders :=
  {o with get := if p.get.isSome then p.get else o.get
          action := fun i => if (p.action i).opcode = 0 then o.action i else p.action i}

theorem patch_nil (o : Orders) : patch o {} = o := rfl

theorem patch_act (o p : Orders) (j : ℕ) (a : Act) (h : a.opcode ≠ 0) :
    patch o (p.act j a) = (patch o p).act j a := by
  simp only [Orders.act,patch]
  congr 1
  funext i
  by_cases e : i = j <;> simp [e,h]

theorem patch_fill (o p : Orders) (j : ℕ) (b : Bool) :
    patch o (p.constant j b) = (patch o p).constant j b := by
  unfold Orders.constant
  have h : (Act.fill b).opcode ≠ 0 := by cases b <;> decide
  rw [patch_act _ _ _ _ h,patch_act _ _ _ _ h]

theorem patch_vote (o p : Orders) (j a b c : ℕ) :
    patch o (p.majority j a b c) = (patch o p).majority j a b c := by
  unfold Orders.majority
  dsimp only
  rw [patch_act,patch_act] <;> simp [Act.opcode]

def Wiring.patch {m d : ℕ} {u v : Sample → Orders} (x : Wiring m (d+1) u)
    (y : Wiring m (d+1) v) : Wiring m (d+7) (fun t => Live.patch (u t) (v t)) :=
  ⟨x.put.widen (by omega),
    (Duo.choose (Flag.yes y.get.present) y.get x.get).widen (by omega),
    fun i => (x.move i).widen (by omega),
    fun i => Operation.choose ((y.act i).code.eq (Form.const 0))
      ((x.act i).widen (by omega)) ((y.act i).widen (by omega))⟩

structure Stencil (m d : ℕ) (f : Sample → Orders → Orders) where
  row : Wiring m d (fun x => f x {})
  accurate : ∀ x o, patch o (f x {}) = f x o

namespace Stencil
variable {m d e : ℕ} {u v : Sample → Orders → Orders}

def widen (x : Stencil m d u) (h : d ≤ e := by decide) : Stencil m e u :=
  ⟨x.row.widen h,x.accurate⟩

def idle : Stencil m (d+1) (fun _ => id) :=
  ⟨Wiring.clear,fun _ => patch_nil⟩

def choose {p : Sample → Prop} [DecidablePred p] (c : Test m d p)
    (x : Stencil m d u) (y : Stencil m d v) :
    Stencil m (d+2) (fun t => if p t then u t else v t) :=
  ⟨(Wiring.choose c x.row y.row).rename (by intro t; by_cases h : p t <;> simp [h]),
    by
      intro t o
      by_cases h : p t <;> simp only [h,↓reduceIte]
      · exact x.accurate t o
      exact y.accurate t o⟩

def rename (x : Stencil m d u) (h : ∀ t, u t = v t) : Stencil m d v := (funext h) ▸ x

def apply (x : Stencil m (d+1) u) {a : Sample → Orders} (o : Wiring m (d+1) a) :
    Wiring m (d+7) (fun t => u t (a t)) :=
  (o.patch x.row).rename (fun t => x.accurate t (a t))

end Stencil
end
end Gacs.Paper.Uniform.Live
