module

public import Gacs.Paper.Uniform.LiveDemand

/-! I → F. A common branch computes the pending request,
local assignments and running courier leg. A suppressed
request has no effect even if its spare fields are nonzero. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live
open Template
open scoped Classical
noncomputable section

variable {m d e : ℕ} {p : Sample → Prop} [DecidablePred p]

structure Issued (m d : ℕ) (u : Sample → Option Need) where
  name : Sample → Need
  call : Demand m d name
  enabled : Flag m d (fun t => (u t).isSome)
  exact : ∀ t, u t = some (name t) ∨ u t = none

namespace Issued
variable {u v : Sample → Option Need}

def widen (a : Issued m d u) (h : d ≤ e := by decide) : Issued m e u :=
  ⟨a.name,a.call.widen h,a.enabled.widen h,a.exact⟩

def rename (a : Issued m d u) (h : ∀ t, u t = v t) : Issued m d v := (funext h) ▸ a

def off : Issued m (d+1) (fun _ => none) :=
  ⟨fun t => ⟨t.s,(Access.current t).head.addr,0,.complement,false,.cpt,.cpt⟩,
    ⟨fun _ => rfl,fun _ => rfl,Form.const 0,Form.const 0,Flag.bit false,
      TapeName.fixed .cpt,TapeName.fixed .cpt⟩,Flag.bit false,fun _ => Or.inr rfl⟩

def choose (c : Test m d p) (a : Issued m d u) (b : Issued m d v) :
    Issued m (d+2) (fun t => if p t then u t else v t) :=
  ⟨_,Demand.choose c a.call b.call,Flag.branch c Option.isSome a.enabled b.enabled,
   fun t => by
     by_cases h : p t <;> simp only [h,↓reduceIte]
     · exact a.exact t
     exact b.exact t⟩

end Issued

structure Schedule (m d : ℕ) (u : Sample → Task) where
  leg : Flight m d (fun t => (u t).leg)
  localOps : Stencil m d (fun t => (u t).assign)
  request : Issued m d (fun t => (u t).pending)

namespace Schedule
variable {a b : Sample → Task}

def widen (a : Schedule m d b) (h : d ≤ e := by decide) : Schedule m e b :=
  ⟨a.leg.widen h,a.localOps.widen h,a.request.widen h⟩

def rename (x : Schedule m d a) (h : ∀ t, a t = b t) : Schedule m d b := (funext h) ▸ x

def idle : Schedule m (d+1) (fun _ => blank) := ⟨Flight.off,Stencil.idle,Issued.off⟩
def copy {f : Sample → Option Leg} (u : Flight m (d+1) f) :
    Schedule m (d+1) (fun t => Live.copy (f t)) := ⟨u,Stencil.idle,Issued.off⟩

def act {f : Sample → Orders → Orders} (u : Stencil m (d+1) f) :
    Schedule m (d+1) (fun t => assign (f t)) := ⟨Flight.off,u,Issued.off⟩

def work (plan : Access.Plan) {n : Sample → ℕ} {j : Sample → Scope}
    {u v : Sample → Track} (scope : Form m (d+1) (fun t => (j t).number))
    (read : Bool) (x : TapeName m (d+1) u) (y : TapeName m (d+1) v) (z : Form m (d+1) n) :
    Schedule m (d+1) (fun t => (Access.visit plan t).work (j t) read (u t) (v t) (n t)) :=
  ⟨Flight.off,Stencil.idle,
   ⟨fun t => ⟨t.s,(Access.current t).head.addr,n t,j t,read,u t,v t⟩,
    ⟨fun _ => rfl,fun _ => rfl,z,scope,Flag.bit read,x,y⟩,
    Flag.bit true,fun _ => Or.inl rfl⟩⟩

def choose (c : Test m d p) (x : Schedule m d a) (y : Schedule m d b) :
    Schedule m (d+2) (fun t => if p t then a t else b t) :=
  ⟨(Flight.choose c x.leg y.leg).rename (by intro t; by_cases h : p t <;> simp [h]),
   (Stencil.choose c x.localOps y.localOps).rename (by intro t; by_cases h : p t <;> simp [h]),
   (Issued.choose c x.request y.request).rename (by intro t; by_cases h : p t <;> simp [h])⟩

end Schedule
end
end Gacs.Paper.Uniform.Live
