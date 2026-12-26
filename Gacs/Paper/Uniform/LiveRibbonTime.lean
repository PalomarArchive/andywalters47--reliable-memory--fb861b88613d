module

public import Gacs.Paper.Uniform.LiveRibbonComplete

/-! §19.11. One simultaneous physical line after all packets,
before either explicit post or read-back can change them. Every
site has left Refresh or Update. The 65Q bound lies inside the
first paid guard of the ensuing pass. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.Repair
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z : ℕ}


def done (s : Level) (p : Plan) := s.next.process+(bench p s).refreshCost
def stop (s : Level) (p : Plan) := 132*done s p + 65*s.next.Q

def physical (v : Literal p m) (d : Seed s) (x : ℤ) (t : ℕ) (q : Piece s.next) :=
  Fabric.gather s.next fun j =>
    d.array v (x+sourceColumn s.next q.val j.val) t (payloadAt (unitAt j.val))

theorem gap (w : Visit) {n b : ℕ} (cmd : Command w.s n b)
    (e : t < w.gap) : w.after cmd t = blank := by
  have cost : w.gap ≤ w.passCost := by unfold Visit.passCost;omega
  rw [Visit.after,ite_eq_left (show t < 3*w.passCost by omega),
    Nat.mod_eq_of_lt (e.trans_le cost),Visit.pass,ite_eq_left e]

theorem guarded {y : Wave.Triple s} (fee : Funded v (task y)) :
    Series v y (done s p) (bench p s).gap (fun _ => Act.keep) := by
  let w := bench p s
  have g : s.next.process+w.total ≤ s.next.growing := w.inTime fee.ready
  unfold Visit.total at g
  constructor
  intro ℓ e
  have small : ℓ < w.gap := e
  refine ⟨?_,?_⟩
  · change s.next.process ≤ s.next.process+w.refreshCost+ℓ ∧
      s.next.process+w.refreshCost+ℓ < s.next.growing
    omega
  intro i _
  have eq : done s p + ℓ - s.next.process = (visitAt p s i).refreshCost + ℓ := by
    rw [done,Nat.add_assoc,Nat.add_sub_cancel_left];rfl
  rw [issuedAt,eq,workJob]
  let u := visitAt p s i
  change installs (if u.refreshCost + ℓ < u.refreshCost then u.repair _ _
      else u.after _ (u.refreshCost+ℓ-u.refreshCost)) _
  rw [ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)),
    Nat.add_sub_cancel_left]
  erw [gap u (targetOrder v y) (show ℓ < u.gap from e)]
  exact installs_idle

variable {root : Turn.seat s.next x = 0} {y : Wave.Triple s}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (cd : Writing p s)
    (room : Slot.boxes ≤ mailCount s)
include h reads md cd room

omit room in
theorem stillIn (r : Wave.inside s.next i) (l : Piece s) :
    d.array v (x+i) (stop s p) (payloadAt l) =
      d.array v (x+i) (date s.next i (done s p)) (payloadAt l) := by
  have a := sides _ _ r
  have lo : date s.next i (done s p) ≤ stop s p := by unfold stop date;omega
  have hi : stop s p ≤ date s.next i (done s p+(bench p s).gap) := by
    change 132*done s p+65*s.next.Q ≤ 132*(done s p+120*s.next.Q)+skew s.next i
    omega
  generalize stop s p = b at *
  induction b,lo using Nat.le_induction with
  | base => rfl
  | succ b e ih =>
    obtain ⟨_,age,job,moment⟩ := (guarded reads.cost).pulse r e hi
    exact (piecesFixed h reads md cd r age job moment l).trans (ih (by omega))

theorem physicalEnd (q : Piece s.next) :
    physical v d x (stop s p) q = physical v d x 0 q := by
  refine Eq.trans ?_ (toStart h reads md cd room q)
  unfold physical field LocalCopy.packed
  apply congrArg (Fabric.gather s.next)
  funext j
  exact stillIn h reads md cd (trueColumn q j) _

end
end Gacs.Paper.Uniform.Live.Systematic.Repair
