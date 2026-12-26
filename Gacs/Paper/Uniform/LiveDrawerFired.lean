module

public import Gacs.Paper.Uniform.LiveDrawerPulse

/-! §19.11. At the physical end of the gate interval, every
old result address holds the bit produced by the declared gate,
with no requirement on the untouched columns. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.Drawer
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Repair Recover ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N k : ℕ}


variable {r n₀ n₁ n₂ n₃ : ℕ} {y : Wave.Triple s} {side : Option Bool}
variable {op : Act} {z : Strong.Word (Fabric.width s.next.next)}
variable {root : Turn.seat s.next x = 0}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (cd : Writing p s)
    (room : Slot.boxes ≤ mailCount s)
include h reads md cd room

theorem fired (u : Pulse v y n op) (e : Evaluates (bank v d x n) op z) :
    tray v d x (n+s.next.Q) Slot.updated 0 = z := by
  refine Eq.trans ?_ (Fabric.assemble s.next z)
  apply congrArg (Fabric.gather s.next)
  funext j
  let i := ((0+j.val : ℕ):ℤ)
  let t := date s.next i (n+s.next.Q)-1
  have addr : Wave.inside s.next i := subcolumn (Repair.fitsAt _).1 j
  have q := (stages s.next).1
  have lo : date s.next i n ≤ t := by unfold t date;omega
  have hi : t+1 = date s.next i (n+s.next.Q) := by unfold t date;omega
  have lt : t < date s.next i (n+s.next.Q) := by omega
  have read := arguments h reads md cd room u j lo lt
  have eq : Evaluates (actualBank room (d.pack v x t i)) op (Fabric.read s.next z j) := by
    rw [read]
    exact e.project (fun b => Fabric.address s.next (j,b))
  obtain ⟨a,age,⟨call,simple⟩,during⟩ := u.atTime j lo lt
  have clock := (h.sound t (by
    have := during.time addr (by have := lengths s.next age;omega)
    omega) (during.late age)).clock
  have f := shown call cd d x t
  have on : Mail.code (LocalCopy.outgoing v d x i t y a) Slot.updated false = (none,op) :=
    (f.2.2 Slot.updated (by decide) (.inr simple)).trans (by rw [Repair.modify,ite_eq_left rfl])
  change atAge v d x i (n+s.next.Q) Slot.updated = _
  rw [atAge,Repair.observed _ _ _ _ _ room (by decide),← hi,
    Seed.next_mail clock x i reads.cost,(LocalCopy.broad h reads addr age during md cd.inner).1]
  exact emit ((slots Access.fixed s).bus s) (v.out (extra m) (suffix m) (d.site v x t i))
    (d.pack v x t i) _ room f.1 on eq


end
end Gacs.Paper.Uniform.Live.Systematic.Drawer
