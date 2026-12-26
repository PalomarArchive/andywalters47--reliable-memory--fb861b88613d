module

public import Gacs.Paper.Uniform.LiveBandTerminal

/-! §19.12. At every late physical step the two pieces of redundancy are preserved and the complement check is copied on precisely the switch at the period boundary. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity.Bands
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Systematic Systematic.Repair Systematic.ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N b c k j z r : ℕ} {y : Wave.Triple s}


def here (v : Literal p m) (d : Seed s) (x i : ℤ) (t k : ℕ) (j : Bool) :=
  oldWord v d x i t (.bank (Slot.box k j)) 0

def address (room : Slot.boxes ≤ mailCount s) (l : k < 30) (j : Bool) : Box s :=
  ⟨Slot.box k j,smallBox room (allocated s l j)⟩

theorem site (room : Slot.boxes ≤ mailCount s) (l : k < 30) (j : Bool) :
    here v d x i t k j = d.array v (x+i) t (mailAt (address room l j)) :=
  part_box (d.array v (x+i) t) (address room l j) 0

variable {root : Turn.seat s.next x = 0}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (room : Slot.boxes ≤ mailCount s)
    (a : Wave.inside s.next i)
include h reads md room a

theorem publication (lo : date s.next i s.next.growing ≤ t) (hi : t < Rest.common s.next) :
    (∀ j, here v d x i (t+1) Slot.redun j = here v d x i t Slot.redun j) ∧
    here v d x i (t+1) (published s.next i (t+1)) true =
      here v d x i t (published s.next i t) true := by
  let z := (d.site v x t i).blur
  let o := (p.call z).effect.orders
  have c := (h.absolute t (hi.trans (Rest.ready _))).clock
  have caseAt : (current z).head.member = true ∧ Rest.idleAge z.s (current z).head.age := by
    rcases lt_or_ge t (date s.next i s.next.U) with b|b
    · exact Rest.late (root:=root) h a lo b
    have r := Rest.again (root:=root) h a b hi.le
    exact ⟨r.1,.inl r.2⟩
  have keep := noStack p md caseAt.1 caseAt.2
  have nil : ∀ w : Box s, without o w := by unfold o;simp [without,keep.1]
  constructor
  · intro j
    have e := kept p md caseAt.1 caseAt.2 j (.inl (rfl : Slot.redun = _))
    rw [site room (by decide),site room (by decide),Seed.next_mail c x i reads.cost _]
    exact packetSame _ _ _ o (address room (k:=Slot.redun) (by decide) j) (nil _)
      (Prod.mk.inj e).1 (Prod.mk.inj e).2
  rw [site room (ageOf _ _ _),site room (ageOf _ _ _),Seed.next_mail c x i reads.cost _]
  rcases lt_trichotomy (t+1) (date s.next i s.next.U) with b|b|b
  · have e := kept p md caseAt.1 caseAt.2 true (.inr (rfl : Slot.hold = _))
    have k : published s.next i t = Slot.hold := ite_eq_left (by omega)
    have l : published s.next i (t+1) = Slot.hold := ite_eq_left b
    simp only [address,k,l]
    exact packetSame _ _ _ o (address room (k:=Slot.hold) (by decide) true) (nil _)
      (Prod.mk.inj e).1 (Prod.mk.inj e).2
  · have e := moves p md caseAt.1 caseAt.2 (Rest.crossing (root:=root) h a b)
    have k : published s.next i t = Slot.hold := ite_eq_left (by omega)
    have l : published s.next i (t+1) = Slot.util := ite_eq_right (by omega)
    simp only [address,k,l]
    exact packetRead _ _ _ o (address room (k:=Slot.util) (by decide) true)
      (address room (k:=Slot.hold) (by decide) true) (nil _) none e
  have again := Rest.again (root:=root) h a (by omega) hi.le
  have stay := Rest.still p md caseAt.1 caseAt.2 (Rest.before
    (again.2.trans (by change s.next.compute < s.next.U-1;have := stages s.next;omega)))
  have k : published s.next i t = Slot.util := ite_eq_right (by omega)
  have l : published s.next i (t+1) = Slot.util := ite_eq_right (by omega)
  simp only [address,k,l]
  exact packetSame _ _ _ o (address room (k:=Slot.util) (by decide) true) (nil _)
    (stay.2.2 false false true).1 (stay.2.2 false false true).2


end
end Gacs.Paper.Uniform.Live.Parity.Bands
