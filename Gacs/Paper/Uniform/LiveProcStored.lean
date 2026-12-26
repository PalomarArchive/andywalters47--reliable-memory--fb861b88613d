module

public import Gacs.Paper.Uniform.LiveProcActual

/-! §19.11. From the real Process entry through the Grow age, the three passes preserve the upper bit including the actual selected coin. -/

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

namespace Proc
variable {root : Turn.seat s.next x = 0}


private theorem unmix (a c b : Bool) (h : (a ^^ c) = b) : a = (b ^^ c) := by
  subst h
  cases a <;> cases c <;> rfl

/-- The draw offered at the Process entry: the coin at the stem, zero elsewhere. -/
def drawn (p : Plan) (d : Seed s) (x : ℤ) (j : Draw.Strip s) : Bool :=
  if j.val = Desk.stem Access.fixed s.next then Draw.coin p d x else false

variable (h : Colonies v d) (codec : p.codec = wires) (mode : p.mode = .guarded)
    (reads : TwoReads v d root y) (j : Draw.Strip s)

theorem room (cost : Funded v (task y)) (j : Draw.Strip s) : Wave.inside s.next j.val := by
  have e : (task y).trailer < (task y).q := by have := narrow_room (task y);omega
  have g : j.val ≤ (task y).trailer := Nat.le_of_lt_succ j.isLt
  exact ⟨by omega,Int.ofNat_lt.mpr (g.trans_lt (e.trans cost.narrow))⟩

include h codec mode reads
omit mode in
theorem drawAt :
    word v d x j.val (entry s.next j.val) 110 = drawn p d x j := by
  have bit := congrArg Prod.snd (Draw.remains h codec reads.cost root
    (room (y:=y) reads.cost j) (Draw.lasts (Draw.funded reads.cost) _).le le_rfl)
  change (d.memo v x (entry s.next j.val) j.val).narrow randOut =
    if (j.val:ℤ).toNat = Desk.stem Access.fixed s.next then Draw.coin p d x else false at bit
  rw [Int.toNat_natCast] at bit
  exact bit

theorem entered (lo : entry s.next j.val ≤ t) (hi : t ≤ date s.next j.val s.next.growing) :
    Kept (place p s.next j.val) (drawn p d x j) (Draw.expected v d x y j)
      (elapsed s.next j.val t) (word v d x j.val t) := by
  induction t,lo using Nat.le_induction with
  | base =>
    have e : elapsed s.next j.val (entry s.next j.val) = 0 := by
      rw [elapsed,entry_date,date_count,Nat.sub_self]
    rw [e]
    have dr := drawAt h codec reads j
    refine Kept.start dr (unmix _ _ _ ?_)
    rw [← dr]
    exact Draw.overlayInput h codec mode reads j
  | succ n l ih =>
    have f := step h codec mode reads (room (y:=y) reads.cost j) l hi
    exact Kept.advance (ih (by omega))
      (fun ne => ite_eq_right (fun eq => ne ((Int.toNat_natCast _).trans eq))) f
      (by unfold elapsed Wave.count;omega) (by unfold elapsed Wave.count;omega)

theorem atGrow :
    word v d x j.val (date s.next j.val s.next.growing) 8 = Draw.expected v d x y j := by
  have st := stages s.next
  have e : entry s.next j.val ≤ date s.next j.val s.next.growing := by
    rw [entry_date];unfold date;omega
  apply (entered h codec mode reads j e le_rfl).committed
  rw [elapsed,date_count]
  have a := (times (place p s.next j.val)).2.2.2.2
  have b := Visit.inTime (place p s.next j.val) reads.cost.ready
  change s.next.process + _ ≤ s.next.growing at b
  omega

end Proc

end
end Gacs.Paper.Uniform.Live.Systematic
