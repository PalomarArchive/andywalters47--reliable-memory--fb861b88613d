module

public import Gacs.Paper.Uniform.LiveBandSuffix

/-! §19.11. The reverse spread writes a packet with genuine checks at the end of its own slot. Earlier packets remain coded through every subsequent slot, whether the branch shifts or stays idle. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity.Bands
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Systematic Systematic.Repair Systematic.ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z r : ℕ} {y : Wave.Triple s}


variable {root : Turn.seat s.next x = 0}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (cd : Writing p s) (room : Slot.boxes ≤ mailCount s)
include h reads md cd room

theorem before {u : Bool} (e : a < s.next.next.P)
    (run : SpanAt v y n ((bench p s).cycle u) (one p s u a)) :
    let m := n+backAt (bench p s) u
    Stays v d x n m Slot.redun ∧ ∀ q, Repair.field v d x m q = Repair.field v d x n q := by
  have st := holds h reads md cd room (by decide : Slot.redun < 30) (inSpan run)
    (fun i t _ => firstRows s (visitAt p s i) a t u)
  refine ⟨st.next (still h reads md cd room run),?_⟩
  intro q
  refine ((votedAt run h reads md cd room).1.pieces q).trans ?_
  cases u
  · exact (refresh run h reads md cd room e rfl).1.pieces q
  by_cases f : a+1 < s.next.next.P
  · exact (receiveNext run h reads md cd room f rfl).1.pieces q
  exact (receiveEdge run h reads md cd room (not_lt.mp f) rfl).1.pieces q

theorem earlier {ok : Height.Scale s.plan r} {q : Piece s.next}
    (e : a < s.next.next.P) (l : q.val < a) (prev : Complete v d x (reserveAt s p a) ok q) :
    Complete v d x (reserveAt s p (a+1)) ok q := by
  let u := updateMode y
  have run := Repair.work reads.cost e
  have old := before h reads md cd room e run
  have f := prev.next old.1 (old.2 q)
  have fit := fitsBack s.next e u
  apply suffix h reads md cd room e
  erw [shiftAt,← Nat.add_assoc,Complete,restPacket h reads md cd room fit (Repair.back run) q (fun _ => l.ne)]
  exact leftOut h reads md cd room fit (Repair.back run) q l.ne f

omit cd in
theorem newest (setup : p.setup = 305) (ok : Height.Scale s.plan r)
    (codec : p.codec = Syntax.program) (q : Piece s.next) :
    Complete v d x (reserveAt s p (q.val+1)) ok q := by
  have cd : Writing p s := .inr ⟨codec,setup,r,ok⟩
  let u := updateMode y
  have run := Repair.work reads.cost q.isLt
  have fit := fitsBack s.next q.isLt u
  have code := Bands.voted h reads md setup room ok codec q
  have w := (votedAt run h reads md cd room).2
  apply suffix h reads md cd room q.isLt
  erw [shiftAt,← Nat.add_assoc,Complete,Repair.field,
    loadPacket h reads md cd.inner room fit (Repair.back run),← tray_eq,w]
  exact Bands.loaded h reads md cd room fit (Repair.back run) q rfl code

omit cd in
theorem afterRepair (setup : p.setup = 305) (ok : Height.Scale s.plan r)
    (codec : p.codec = Syntax.program) (q : Piece s.next) :
    Complete v d x (done s p) ok q := by
  have cd : Writing p s := .inr ⟨codec,setup,r,ok⟩
  rw [done,← finished]
  suffices ∀ l, q.val+1 ≤ l → l ≤ s.next.next.P → Complete v d x (reserveAt s p l) ok q
    from this _ q.isLt le_rfl
  intro l b e
  induction l,b using Nat.le_induction with
  | base => exact newest h reads md room setup ok codec q
  | succ l a ih => exact earlier h reads md cd room e a (ih (by omega))


end
end Gacs.Paper.Uniform.Live.Parity.Bands

