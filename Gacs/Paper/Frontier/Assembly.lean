module

public import Gacs.Paper.Frontier.Foundation
public import Gacs.Paper.Uniform.LiveParityPlan
public import Gacs.Paper.Uniform.LiveFunding

/-! §§11, 19 → F and L. Build the actual tower, including its bottom
rule and source, for any one literal program with 128 boxes. The per-level
error-correcting packet reader and its laws are separate obligations. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open Eleven SelfOrg Twelve Gacs.Paper.Uniform Live Live.Access
open scoped Classical Template.Eval
noncomputable section
namespace Assembly
variable {p : Plan} (v : Literal p 128)

theorem slots_eq : Physical.fixed = Access.fixed := rfl

def factor (g : Layout) := Store.coefficient Physical.fixed g.h

def tower (g : Layout) : Tower :=
  ⟨⟨g,(Desk.machine v).source Template.calls (Fabric.multiplier (factor g) g.h),p⟩⟩

def threshold : ℕ :=
  Fabric.threshold ((Desk.machine v).rules Template.calls) (Store.coefficient Physical.fixed 129) 129

variable {g : Layout}

/-- Transport the actual text to the header width of the selected
layout. Only this natural index changes and the instructions do not. -/
def forSize (g : Layout) (ok : g.h = 129) : Literal p (g.h-1) :=
  (show 128 = g.h-1 by omega) ▸ v

theorem same_machine (ok : g.h = 129) : Desk.machine v = Desk.machine (forSize v g ok) := by
  have aux {m : ℕ} (e : 128=m) :
      Desk.machine v = Desk.machine (p:=p) (m:=m) (e ▸ v) := by
    subst m
    rfl
  exact aux (show 128 = g.h-1 by omega)

theorem same_program (ok : g.h = 129) :
    (tower v g).program = (Desk.machine (forSize v g ok)).source Template.calls
      (Fabric.multiplier (factor g) g.h) := by
  change (Desk.machine v).source _ _ = _
  rw [←same_machine v ok]

theorem paid (ok : g.h = 129) (h : threshold v ≤ g.R) :
    Fabric.threshold ((Desk.machine (forSize v g ok)).rules Template.calls)
      (factor g) g.h ≤ g.R := by
  rw [←same_machine v ok,factor,ok]
  exact h

/-- All numerical fields and the source equality of Frontier hold
for the indicated tower independently of the reader still to be supplied. -/
structure Sized (d : Goal) (K : ℕ) (v : Literal p 128) where
  layout : Layout
  degree : ℕ
  scale : Parity.Height.Scale layout degree
  space : ∀ n, let s : Level := ⟨layout,n⟩
    Desk.stem Access.fixed s + 1 ≤ Parity.Height.checks s * (54*s.P)
  margins : Lift21.Margins d.val layout
  cost : layout.K = K
  width : layout.h = 129
  funds : threshold v ≤ layout.R
  funded : ∀ n (y : Desk.Wave.Triple ⟨layout,n⟩), Desk.Funded v (Desk.Wave.task y)

variable {d : Goal} {K : ℕ} {v : Literal p 128}

namespace Sized
variable (h : Sized d K v)

def frame : Tower := tower v h.layout

def withReader (read : ∀ n, Wires h.frame n) : Design := ⟨h.frame,read⟩

variable (read : ∀ n, Wires h.frame n)
def program : (h.withReader read).Instructions := forSize v h.layout h.width

theorem front :
    let r := h.withReader read
    Eleven.funded r.plan ∧
    2 * SelfOrg.cost ≤ r.plan.R ∧
    Lift21.speed * SelfOrg.rate d.val r.plan ≤ (r.plan.a:ℝ)^2 ∧
    Lift21.wideEnough ≤ r.plan.R ∧
    r.program = (Desk.machine (h.program read)).source Template.calls
      (Fabric.multiplier r.coefficient r.plan.h) ∧
    Fabric.threshold ((Desk.machine (h.program read)).rules Template.calls)
      r.coefficient r.plan.h ≤ r.plan.R :=
  ⟨h.margins.ready.1,h.margins.ready.2,h.margins.enough,h.margins.smallGap,
    same_program v h.width,paid v h.width h.funds⟩
end Sized

theorem attainable (d : Goal) (K : ℕ) (pos : 2^19 ≤ K) (v : Literal p 128) :
    Nonempty (Sized d K v) := by
  obtain ⟨l,r,sl,ok,f,w,h,all⟩ := Parity.Height.available v d.val d.property K pos (threshold v)
  exact ⟨⟨l,r,sl,fun n => (all n).1,ok,f,w,h,fun n => (all n).2⟩⟩

/-- One tower can be picked for each exponent before any history
is drawn. The supplied program, including the wiring, is unchanged. -/
def build (d : Goal) (K : ℕ) (pos : 2^19 ≤ K) (v : Literal p 128) :=
  (attainable d K pos v).some

end Assembly
end
end Gacs.Paper.Frontier
