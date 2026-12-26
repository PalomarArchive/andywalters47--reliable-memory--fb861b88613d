module

public import Gacs.Paper.Uniform.LiveRibbonRounds

/-! §19.11 → §20. The entire Refresh or Update schedule,
from the first Process call through the end of the last
reserved cycle. The first packet, every successor, and
the final packet all use the actual physical calendar. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.Repair
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z : ℕ}

variable {f : ℕ → Act} {u : Bool} {j₀ j₁ n₀ n₁ n₂ n₃ : ℕ} {ok : ℕ → Prop}


def Rolling (v : Literal p m) (d : Seed s) (x : ℤ) (y : Wave.Triple s) (a : ℕ) :=
  HeldOn v d x s.next.process (reserveAt s p a) safeLane ∧
  ∀ e : a < s.next.next.P, updateMode y = true →
    center v d x (reserveAt s p a) = field v d x s.next.process ⟨a,e⟩

variable {root : Turn.seat s.next x = 0} {y : Wave.Triple s}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (cd : Writing p s)
    (room : Slot.boxes ≤ mailCount s)
include h reads md cd room


theorem packetZero : Rolling v d x y 0 := by
  have pre := priorJobs reads.cost
  have r := firstJobs reads.cost
  have t : reserveAt s p 0 = s.next.process+100*s.next.Q := by
    rw [reserveAt,Nat.zero_mul,Nat.add_zero]
  unfold Rolling
  rw [t]
  cases e : updateMode y with
  | false =>
    rw [e] at pre
    exact ⟨(heldIdle h reads md cd room pre).limit (fun _ _ _ => trivial),fun _ g => by cases g⟩
  | true =>
    rw [e] at pre
    rw [LocalCopy.beginAt,e] at r
    have g : FromTo s.next (Slot.received false) (Slot.toUpdate 0) 0 0 :=
      ⟨by decide,by decide,by decide,(fitsAt _).1,(fitsAt _).1⟩
    have a := moving h reads md cd room g pre
    have b := packOut h reads md cd room (firstFits s.next true) r
    rw [show s.next.process+100*s.next.Q=s.next.process+firstAge s.next true+60*s.next.Q by
      simp only [firstAge,ite_true];omega]
    refine ⟨(a.1.limit ?_).next (b.1.limit ?_),fun _ _ => b.2.trans (a.1.pieces _)⟩
    · unfold safeLane Slot.toUpdate;intros;omega
    · unfold safeLane firstTarget Slot.toUpdate; simp only [ite_true];intros;omega

theorem packetNext (q : a < s.next.next.P) (past : Rolling v d x y a) :
    Rolling v d x y (a+1) := by
  let w := bench p s
  let start := reserveAt s p a
  let d₀ := w.cycle (updateMode y)
  have r := packetCycle (work reads.cost q) h reads md cd room q
    (fun e => (past.2 q e).trans (past.1.pieces _).symm)
  have gap := heldIdle h reads md cd room (slack reads.cost q)
  have time : reserveAt s p (a+1) = start+d₀+(w.cycle true-d₀) := by
    rw [reached]
    have le : d₀ ≤ w.cycle true := short w _
    change start+w.cycle true = _
    omega
  unfold Rolling
  rw [time]
  refine ⟨(past.1.next r.1).next (gap.limit (fun _ _ _ => trivial)),?_⟩
  intro e g
  have slide := r.2 e g
  exact (gap.lanes (Slot.toUpdate 1) (by decide) trivial _ (fitsAt _).2.1).trans
    (slide.trans (past.1.pieces _))

theorem rolling (small : a ≤ s.next.next.P) : Rolling v d x y a := by
  induction a with
  | zero => exact packetZero h reads md cd room
  | succ a ih => exact packetNext h reads md cd room small (ih (by omega))

theorem repairComplete :
    HeldOn v d x s.next.process (s.next.process+(bench p s).refreshCost) safeLane := by
  rw [← finished]
  exact (rolling h reads md cd room le_rfl).1

theorem toStart (q : Piece s.next) :
    field v d x (s.next.process+(bench p s).refreshCost) q = stackPacket v d x q := by
  refine ((repairComplete h reads md cd room).pieces q).trans ?_
  unfold field LocalCopy.packed stackPacket
  apply congrArg (Fabric.gather s.next)
  funext j
  let w := unitAt (s:=s) j.val
  have e := initialWord h reads md (trueColumn q j) w
  unfold LocalCopy.word oldWord at e
  rw [part_piece _ w] at e
  exact e

end
end Gacs.Paper.Uniform.Live.Systematic.Repair
