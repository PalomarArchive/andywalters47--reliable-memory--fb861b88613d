module

public import Gacs.Paper.Uniform.LiveRestGrow

/-! §19.12. All columns at the same old-state date. After its own Finish a column is still below Compute when even the furthest column crosses. Incoming mail cannot erase the newly installed Util in between. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve Template Access
open scoped Classical
noncomputable section

open Seventeen Desk Desk.Wave
open scoped Template.Eval

open Frontier
variable {s : Level} {p : Plan} {m : ℕ} {v : Literal p m} {d : Seed s}
    {x i : ℤ} {y : Wave.Triple s} {t : ℕ}

namespace Rest
variable {root : Turn.seat s.next x = 0}


def common (s : Level) := 132*s.U+65*s.Q

theorem ready (s : Level) : common s < 132*(s.U+s.process) := by
  have := Fabric.available s
  have st := stages s
  unfold common; omega

theorem joined (a : Wave.inside s i) : date s i s.U ≤ common s := by
  unfold common date;have := sides _ _ a;omega

variable (h : Colonies v d) (codec : p.codec = wires) (mode : p.mode = .guarded)
    (reads : TwoReads v d root y) (j : Draw.Strip s)

include h root in
theorem again (a : Wave.inside s.next i)
    (lo : date s.next i s.next.U ≤ t) (hi : t ≤ common s.next) :
    let z := (d.site v x t i).blur
    (current z).head.member = true ∧ (current z).head.age < s.next.compute := by
  have c := (h.sound t (hi.trans_lt (ready _)) (Wave.paidSince lo (by have := stages s.next;omega))).clock
  refine ⟨decide_eq_true (Seed.member c x i),?_⟩
  have b := Fabric.available s.next
  have g := stages s.next
  have d0 : s.next.U ≤ Wave.count s.next i t ∧ Wave.count s.next i t < s.next.U+s.next.compute := by
    unfold date at lo; unfold common at hi;unfold Wave.count;omega
  have eq := (Seed.located c root a).2
  rw [Nat.mod_eq_sub_mod d0.1,Nat.mod_eq_of_lt (by omega)] at eq
  exact eq.trans_lt (by omega)

include h codec mode reads
theorem complete (lo : date s.next j.val s.next.U ≤ t) (hi : t ≤ common s.next) :
    Proc.word v d x j.val t 2 = Draw.expected v d x y j := by
  induction t,lo using Nat.le_induction with
  | base => exact installed h codec mode reads j
  | succ t l ih =>
    have a := Proc.room reads.cost j
    have c := (h.absolute t (by have := ready s.next;omega)).clock
    have b := again (root:=root) h a l (by omega)
    have young : (current (d.site v x t j.val).blur).head.age < s.next.U-1 :=
      b.2.trans (by have := stages s.next;omega)
    refine ((Seed.returned c x j.val reads.cost).narrow 2 (by decide)).trans ?_
    exact (narrow p mode b.1 (.inl b.2) reads.cost.ready (before young) false).trans (ih (by omega))

theorem simultaneous :
    (fun j : Draw.Strip s => (d.memo v x (common s.next) j.val).narrow 2) =
      Draw.expected v d x y := by
  funext k
  exact complete h codec mode reads k (joined (Proc.room reads.cost k)) le_rfl

end Rest

end
end Gacs.Paper.Uniform.Live.Systematic
