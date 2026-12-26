module

public import Gacs.Paper.Uniform.LiveBandRoute

/-! §19.11. The full slot reserved for each payload cycle includes the shifts after Update and any remaining slack after Refresh. They preserve the stack and both actual check bands. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity.Bands
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Systematic Systematic.Repair Systematic.ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z r : ℕ} {y : Wave.Triple s}


def Complete (v : Literal p m) (d : Seed s) (x : ℤ) (n : ℕ) (ok : Height.Scale s.plan r)
    (q : Piece s.next) := Placed v d x n q ok (Repair.field v d x n q)

theorem Complete.next {ok : Height.Scale s.plan r} {q : Piece s.next}
    (e : Complete v d x n ok q)
    (z : Stays v d x n t Slot.redun)
    (f : Repair.field v d x t q = Repair.field v d x n q) :
    Complete v d x t ok q := by
  rw [Complete,f]
  exact Placed.keep e z

variable {root : Turn.seat s.next x = 0}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (cd : Writing p s) (room : Slot.boxes ≤ mailCount s)
include h reads md cd room

theorem empty {N : ℕ} (l : k < 30)
    (u : Interval v y n N (fun _ => none)) : Stays v d x n (n+N) k := by
  have p₀ : SpanAt v y n N (fun _ _ => blank) := ⟨u.1,u.2.1,u.2.2⟩
  exact holds h reads md cd room l p₀ (fun _ _ _ => Bands.idle _ _)

theorem afterShift {u : Bool}
    (run : SpanAt v y n ((bench p s).cycle u) (one p s u a)) :
    let last := n+shiftAt (bench p s) u
    let stop := n+(bench p s).cycle u
    Stays v d x last stop Slot.redun ∧
      ∀ q, Repair.field v d x stop q = Repair.field v d x last q := by
  dsimp only
  cases u
  · rw [Repair.charged,ite_eq_right (by decide),Nat.add_zero]
    exact ⟨Bands.same _ _ _ _ _,fun _ => rfl⟩
  refine ⟨?_,?_⟩
  · rw [Repair.charged,ite_eq_left rfl,← Nat.add_assoc]
    exact holds h reads md cd room (by decide) (turns run)
      (fun i t b => Bands.slide s (visitAt p s i) a t b)
  by_cases e : a+1 < s.next.next.P
  · exact (rotate run h reads md cd room e).1.pieces
  exact (stand run h reads md cd room (not_lt.mp e)).pieces

theorem suffix {ok : Height.Scale s.plan r} {q : Piece s.next}
    (e : a < s.next.next.P)
    (w : Complete v d x (reserveAt s p a+shiftAt (bench p s) (updateMode y)) ok q) :
    Complete v d x (reserveAt s p (a+1)) ok q := by
  have go := afterShift h reads md cd room (Repair.work reads.cost e)
  have l := slack reads.cost e
  let b := bench p s
  let u := updateMode y
  have eq : reserveAt s p (a+1) = reserveAt s p a + b.cycle u + (b.cycle true-b.cycle u) := by
    rw [reached,Nat.add_assoc,Nat.add_sub_of_le (short b u)]
  rw [eq]
  exact (w.next go.1 (go.2 q)).next (empty h reads md cd room (by decide) l)
    ((heldIdle h reads md cd room l).pieces q)


end
end Gacs.Paper.Uniform.Live.Parity.Bands

