module

public import Gacs.Paper.Uniform.LiveScalarReduced

/-! §19.11. Follow a clean member through the protection window. Before the window both boxes of Hold and the draw are untouched. Inside it the low source (draw, buffer, result) and each box of Hold, of the marked copy, of the votes and of the checks obey the two invariants of the protected arm. At the end of the window every vote bank holds Hold xor the bit printed by its own pass. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity.Scalar
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Systematic Systematic.Repair Systematic.ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n k j r : ℕ} {y : Wave.Triple s}

open Pulse Pulse.BusRun

def agrees (x y : Thread) := ∀ k, core k → x k = y k

theorem respects {A B : Thread} (match₀ : agrees A B) (e : Proc.Event) (nc : e ≠ .commit) :
    agrees (Proc.effect e A) (Proc.effect e B) := by
  intro k g
  cases e with
  | idle => exact match₀ k g
  | commit => contradiction
  | mark =>
    rw [Proc.effect,Proc.mark,Proc.mark]
    split
    · rw [match₀ 8 (.inl rfl),match₀ 110 (.inr (.inr (.inr rfl)))]
    exact match₀ k g
  | load =>
    rw [Proc.effect,Systematic.transfer,Systematic.transfer]
    split
    · exact match₀ 108 (.inr (.inl rfl))
    exact match₀ k g
  | store j =>
    rw [Proc.effect,Systematic.transfer,Systematic.transfer]
    split
    · exact match₀ 50 (.inr (.inr (.inl rfl)))
    exact match₀ k g

variable {root : Turn.seat s.next x = 0}

/-- The window lies between the Process entry and the Grow age. -/
theorem windowDates (c : Funded v (task y)) (i : ℤ) :
    s.next.process ≤ Protection.begin (visitAt p s i) ∧
      Protection.begin (visitAt p s i) + Protection.cut (visitAt p s i) =
        Protection.endAt (visitAt p s i) ∧
      Protection.endAt (visitAt p s i) < s.next.growing ∧
      0 < Protection.cut (visitAt p s i) := by
  have z := Proc.sizes (visitAt p s i)
  have cal : s.next.process + (visitAt p s i).total ≤ s.next.growing :=
    Visit.inTime (visitAt p s i) c.ready
  have bg : Protection.begin (visitAt p s i) =
      s.next.process + (visitAt p s i).refreshCost := rfl
  have en : Protection.endAt (visitAt p s i) =
      Protection.begin (visitAt p s i) + Protection.cut (visitAt p s i) := rfl
  have tot : (visitAt p s i).total = (visitAt p s i).refreshCost +
      3*(visitAt p s i).passCost + 2*(visitAt p s i).gap + 181*(visitAt p s i).s.Q := rfl
  omega

theorem holdEarly (h : Colonies v d) (reads : TwoReads v d root y) (md : p.mode = .guarded)
    (codec : p.codec = Syntax.program) (a : Wave.inside s.next i) (c : Bool)
    (lo : entry s.next i ≤ t)
    (hi : t ≤ date s.next i (Protection.begin (visitAt p s i))) :
    Proc.word v d x i t (Slot.box Slot.hold c) =
      Proc.word v d x i (entry s.next i) (Slot.box Slot.hold c) := by
  have w := windowDates reads.cost (p:=p) i
  induction t,lo using Nat.le_induction with
  | base => rfl
  | succ t lo ih =>
    have young : Wave.count s.next i t < Protection.begin (visitAt p s i) := by
      rw [entry_date] at lo;unfold date at lo hi;unfold Wave.count;omega
    have top : t < date s.next i s.next.growing := by unfold date at hi ⊢;omega
    exact (holdStep h reads md codec a c lo top young).trans (ih (by omega))

theorem drawEarly (h : Colonies v d) (reads : TwoReads v d root y) (md : p.mode = .guarded)
    (ok : Height.Scale s.plan r) (codec : p.codec = Syntax.program)
    (a : Wave.inside s.next i) (lo : entry s.next i ≤ t)
    (hi : t ≤ date s.next i (Protection.begin (visitAt p s i))) :
    Proc.word v d x i t 110 = Proc.word v d x i (entry s.next i) 110 := by
  have w := windowDates reads.cost (p:=p) i
  induction t,lo using Nat.le_induction with
  | base => rfl
  | succ t lo ih =>
    have young : Wave.count s.next i t < Protection.begin (visitAt p s i) := by
      rw [entry_date] at lo;unfold date at lo hi;unfold Wave.count;omega
    have top : t < date s.next i s.next.growing := by unfold date at hi ⊢;omega
    have bg : Protection.begin (visitAt p s i) =
        s.next.process + (Proc.place p s.next i).refreshCost := rfl
    have fresh : Proc.elapsed s.next i t < (Proc.place p s.next i).refreshCost := by
      rw [entry_date] at lo;unfold date at lo;unfold Proc.elapsed Wave.count at young ⊢;omega
    have ev : Proc.event (Proc.place p s.next i) (Proc.elapsed s.next i t) = .idle := by
      unfold Proc.event
      exact ite_eq_left fresh
    have e := step h reads md ok codec a lo top (by omega) 110 (.inr (.inr (.inr rfl)))
    rw [ev] at e
    exact e.trans (ih (by omega))

theorem fed (h : Colonies v d) (reads : TwoReads v d root y) (md : p.mode = .guarded)
    (ok : Height.Scale s.plan r) (codec : p.codec = Syntax.program)
    (a : Wave.inside s.next i) {e : Bool}
    (he : Proc.word v d x i (entry s.next i) 110 = e)
    (off : (visitAt p s i).addr.toNat ≠
      Frontier.Binary.width s.next.next + utility s.next.next → e = false)
    (lo : date s.next i (Protection.begin (visitAt p s i)) ≤ t)
    (hi : t ≤ date s.next i (Protection.endAt (visitAt p s i))) :
    Rails.Fed (visitAt p s i) e
      (Wave.count s.next i t - Protection.begin (visitAt p s i)) (Proc.word v d x i t) := by
  have w := windowDates reads.cost (p:=p) i
  induction t,lo using Nat.le_induction with
  | base =>
    rw [date_count,Nat.sub_self]
    exact Rails.Fed.start ((drawEarly h reads md ok codec a
      (by rw [entry_date];unfold date;omega) le_rfl).trans he)
  | succ t lo ih =>
    have on : Protection.begin (visitAt p s i) ≤ Wave.count s.next i t := by
      unfold date at lo;unfold Wave.count;omega
    have off' : Wave.count s.next i t < Protection.endAt (visitAt p s i) := by
      unfold date at lo hi;unfold Wave.count;omega
    have first : entry s.next i ≤ t := by rw [entry_date];unfold date at lo ⊢;omega
    have top : t < date s.next i s.next.growing := by unfold date at hi ⊢;omega
    exact Rails.Fed.advance (ih (by omega)) off (armStep h reads ok codec a first top on off')
      (by unfold Wave.count;omega) (by unfold Wave.count;omega)

/-- One box of a clean member inside the window. The bit printed by pass `l` is read at the end of that pass. -/
theorem boxed (h : Colonies v d) (reads : TwoReads v d root y) (md : p.mode = .guarded)
    (ok : Height.Scale s.plan r) (codec : p.codec = Syntax.program)
    (a : Wave.inside s.next i) (c : Bool)
    (lo : date s.next i (Protection.begin (visitAt p s i)) ≤ t)
    (hi : t ≤ date s.next i (Protection.endAt (visitAt p s i))) :
    Rails.Boxed (visitAt p s i) c.toNat
      (Proc.word v d x i (entry s.next i) (Slot.box Slot.hold c))
      (fun l => Proc.word v d x i (date s.next i (Protection.begin (visitAt p s i) +
        (l+1)*(visitAt p s i).passCost)) (10+2*l+c.toNat))
      (Wave.count s.next i t - Protection.begin (visitAt p s i)) (Proc.word v d x i t) := by
  have w := windowDates reads.cost (p:=p) i
  have hc : c.toNat ≤ 1 := by cases c <;> decide
  have bx : Slot.box Slot.hold c = 8 + c.toNat := by cases c <;> rfl
  induction t,lo using Nat.le_induction with
  | base =>
    rw [date_count,Nat.sub_self]
    refine Rails.Boxed.start ?_
    rw [← bx]
    exact holdEarly h reads md codec a c (by rw [entry_date];unfold date;omega) le_rfl
  | succ t lo ih =>
    have on : Protection.begin (visitAt p s i) ≤ Wave.count s.next i t := by
      unfold date at lo;unfold Wave.count;omega
    have off' : Wave.count s.next i t < Protection.endAt (visitAt p s i) := by
      unfold date at lo hi;unfold Wave.count;omega
    have first : entry s.next i ≤ t := by rw [entry_date];unfold date at lo ⊢;omega
    have top : t < date s.next i s.next.growing := by unfold date at hi ⊢;omega
    refine Rails.Boxed.advance (ih (by omega)) hc
      (armStep h reads ok codec a first top on off')
      (by unfold Wave.count;omega) (by unfold Wave.count;omega) ?_
    intro l _ below above
    have e : t+1 = date s.next i (Protection.begin (visitAt p s i) +
        (l+1)*(visitAt p s i).passCost) := by
      generalize (l+1)*(visitAt p s i).passCost = A at below above ⊢
      unfold date at lo ⊢
      unfold Wave.count at below above on
      omega
    exact congrArg (fun T => Proc.word v d x i T (10+2*l+c.toNat)) e

/-- At the end of the window each vote bank holds Hold at the Process entry xor the bit its own pass printed. -/
theorem stored (h : Colonies v d) (reads : TwoReads v d root y) (md : p.mode = .guarded)
    (ok : Height.Scale s.plan r) (codec : p.codec = Syntax.program)
    (a : Wave.inside s.next i) (c : Bool) (l : Fin 3) :
    Proc.word v d x i (date s.next i (Protection.endAt (visitAt p s i)))
        (Slot.box (Slot.vote l.val) c) =
      (Proc.word v d x i (entry s.next i) (Slot.box Slot.hold c) ^^
        Proc.word v d x i (date s.next i (Protection.begin (visitAt p s i) +
          (l.val+1)*(visitAt p s i).passCost)) (Slot.box (Slot.vote l.val) c)) := by
  have w := windowDates reads.cost (p:=p) i
  have z := Proc.sizes (visitAt p s i)
  have bv : Slot.box (Slot.vote l.val) c = 10+2*l.val+c.toNat := by
    unfold Slot.box Slot.vote;omega
  have st := boxed h reads md ok codec a c
    (t:=date s.next i (Protection.endAt (visitAt p s i))) (by unfold date;omega) le_rfl
  rw [date_count] at st
  rw [bv]
  exact st.stored l.val l.isLt (by omega)


end
end Gacs.Paper.Uniform.Live.Parity.Scalar
