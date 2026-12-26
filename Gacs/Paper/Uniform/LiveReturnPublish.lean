module

public import Gacs.Paper.Uniform.LiveReturnTerminal

/-! §19.12. Both projections at the first common physical date.
The old Hold value is followed across the unique reset and the
new Util side is held until even the last member has finished. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.ReadBack
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Repair Recover
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N b c k j z : ℕ}


variable {g : TableAt} {ok : ℕ → Prop} {q : Task} {L : Place} {f : ℕ → Act}
    {r r₀ r₁ n₀ n₁ n₂ : ℕ} {y : Wave.Triple s}

def published (s : Level) (i : ℤ) (t : ℕ) :=
  if t < date s i s.U then Slot.hold else Slot.util

theorem ageOf (s : Level) (i : ℤ) (t : ℕ) : published s i t < 30 := by
  unfold published;split <;> decide

variable {root : Turn.seat s.next x = 0}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (room : Slot.boxes ≤ mailCount s)
    (a : Wave.inside s.next i)

include h reads md room a

theorem lateStep (lo : date s.next i s.next.growing ≤ t) (hi : t < Rest.common s.next) :
    let z := (d.site v x t i).blur
    (p.call z).effect.orders.get = none ∧
    Repair.point v d x i (t+1) (published s.next i (t+1)) =
      Repair.point v d x i t (published s.next i t) := by
  let z := (d.site v x t i).blur
  let o := (p.call z).effect.orders
  have c := (h.absolute t (hi.trans (Rest.ready _))).clock
  have caseAt : (current z).head.member = true ∧ Rest.idleAge z.s (current z).head.age := by
    rcases lt_or_ge t (date s.next i s.next.U) with b|b
    · exact Rest.late (root:=root) h a lo b
    have r := Rest.again (root:=root) h a b hi.le
    exact ⟨r.1,.inl r.2⟩
  have keep := noStack p md caseAt.1 caseAt.2
  refine ⟨keep.2,?_⟩
  have nil : ∀ w : Box s, without o w := by unfold o;simp [without,keep.1]
  rw [Repair.observed _ _ _ _ _ room (ageOf _ _ _),Repair.observed _ _ _ _ _ room (ageOf _ _ _),
    Seed.next_mail c x i reads.cost _]
  rcases lt_trichotomy (t+1) (date s.next i s.next.U) with b|b|b
  · have e := keeping p md caseAt.1 caseAt.2 (Rest.notYet (root:=root) h a lo b)
    have k : published s.next i t = Slot.hold := ite_eq_left (by omega)
    have l : published s.next i (t+1) = Slot.hold := ite_eq_left b
    simp only [lower,k,l]
    exact packetSame _ _ _ o (lower room (b:=Slot.hold) (by decide)) (nil _)
      (Prod.mk.inj e).1 (Prod.mk.inj e).2
  · have e := writes p md caseAt.1 caseAt.2 (Rest.crossing (root:=root) h a b)
    have k : published s.next i t = Slot.hold := ite_eq_left (by omega)
    have l : published s.next i (t+1) = Slot.util := ite_eq_right (by omega)
    simp only [lower,k,l]
    exact packetRead _ _ _ o (lower room (b:=Slot.util) (by decide))
      (lower room (b:=Slot.hold) (by decide)) (nil _) none e
  have again := Rest.again (root:=root) h a (by omega) hi.le
  have stay := Rest.still p md caseAt.1 caseAt.2 (Rest.before
    (again.2.trans (by change s.next.compute < s.next.U-1;have := stages s.next;omega)))
  have k : published s.next i t = Slot.util := ite_eq_right (by omega)
  have l : published s.next i (t+1) = Slot.util := ite_eq_right (by omega)
  simp only [lower,k,l]
  exact packetSame _ _ _ o (lower room (b:=Slot.util) (by decide)) (nil _)
    (stay.2.2 false false false).1 (stay.2.2 false false false).2


end
end Gacs.Paper.Uniform.Live.Systematic.ReadBack
