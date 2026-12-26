module

public import Gacs.Paper.Uniform.LiveRibbonSlide

/-! §19.11. One packet, including the physical inverse
spread. The old stack is read and rewritten. Its equality at the
end follows from the computed word at the vote, not an axiom
about the abstract effect of identity Pl-trans. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.Repair
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z : ℕ}

variable {f : ℕ → Act} {u : Bool} {j₀ j₁ n₀ n₁ n₂ n₃ : ℕ} {ok : ℕ → Prop}


def center (v : Literal p m) (d : Seed s) (x : ℤ) (n : ℕ) :=
  tray v d x n (Slot.toUpdate 1) (Live.span s.next)

theorem reduced {v : Literal p m} (a : HeldOn v d x n₀ n₁ retainedLane) :
    HeldOn v d x n₀ n₁ safeLane :=
  a.limit (fun _ _ e => ⟨e.1,.inl e.2⟩)

variable {y : Wave.Triple s} (run : SpanAt v y n ((bench p s).cycle u) (one p s u a))
include run

variable {root : Turn.seat s.next x = 0}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (cd : Writing p s)
    (room : Slot.boxes ≤ mailCount s)
include h reads md cd room

theorem reload (small : a < s.next.next.P)
    (old : tray v d x (n+60*s.next.Q) (firstTarget u) (firstSlot s.next u) =
      field v d x (n+60*s.next.Q) ⟨a,small⟩) :
    HeldOn v d x (n+60*s.next.Q) (n+shiftAt (bench p s) u) retainedLane := by
  have b := votedAt run h reads md cd room
  have p := packIn h reads md cd room (fitsBack s.next small u) (back run)
    (b.2.trans (old.trans (b.1.pieces _).symm))
  rw [shiftAt,← Nat.add_assoc]
  exact (b.1.limit (fun _ _ e => e.2)).next (p.limit (fun _ _ e => e.1))

theorem packetCycle (small : a < s.next.next.P)
    (old : u = true → center v d x n = field v d x n ⟨a,small⟩) :
    let t := n+(bench p s).cycle u
    HeldOn v d x n t safeLane ∧
    ∀ step : a+1 < s.next.next.P, u = true →
      center v d x t = field v d x n ⟨a+1,step⟩ := by
  cases u with
  | false =>
    have g := refresh run h reads md cd room small rfl
    have b := reload run h reads md cd room small (g.2.trans (g.1.pieces _).symm)
    refine ⟨?_,fun _ e => by cases e⟩
    apply HeldOn.next _ (reduced b)
    apply g.1.limit
    unfold safeLane Slot.refresh
    intros;omega
  | true =>
    have first (entry : HeldOn v d x n (n+60*s.next.Q) shifted) :
        HeldOn v d x n (n+60*s.next.Q) safeLane ∧
        HeldOn v d x (n+60*s.next.Q) (n+shiftAt (bench p s) true) retainedLane := by
      have current := entry.lanes (Slot.toUpdate 1) (by decide)
        (by unfold shifted;decide) _ (fitsAt s.next).2.1
      have same := current.trans ((old rfl).trans (entry.pieces _).symm)
      refine ⟨entry.limit ?_,reload run h reads md cd room small same⟩
      unfold shifted safeLane Slot.toUpdate;intros;omega
    by_cases step : a+1 < s.next.next.P
    · have g := receiveNext run h reads md cd room step rfl
      obtain ⟨arrive,stay⟩ := first g.1
      have pair := rotate run h reads md cd room step
      have right := stay.lanes (Slot.toUpdate 2) (by decide)
        (by unfold retainedLane stable;decide) _ (fitsAt s.next).2.2
      exact ⟨(arrive.next (reduced stay)).next pair.1,fun _ _ =>
        pair.2.trans (right.trans g.2)⟩
    obtain ⟨arrive,stay⟩ := first (receiveEdge run h reads md cd room (by omega) rfl).1
    exact ⟨(arrive.next (reduced stay)).next (stand run h reads md cd room (by omega)),
      fun e _ => (step e).elim⟩

end
end Gacs.Paper.Uniform.Live.Systematic.Repair
