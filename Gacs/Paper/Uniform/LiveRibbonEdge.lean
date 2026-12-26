module

public import Gacs.Paper.Uniform.LiveRibbonMove

/-! §§19.7–11. The genuine edge cases. For Update the next
packet is unpacked in the third window. At the right boundary
the source is the received edge, with an idle suffix. Refresh
has no left or right shift. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.Repair
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z : ℕ}

variable {f : ℕ → Act} {u : Bool} {j₀ j₁ n₀ n₁ n₂ n₃ : ℕ} {ok : ℕ → Prop}


theorem fitsAt (s : Level) : enough s 0 ∧ enough s (Live.span s) ∧ enough s (2*Live.span s) := by
  have q : 3*Live.span s ≤ s.Q := Fabric.three_windows s
  unfold enough;omega

theorem heldIdle {y : Wave.Triple s} {root : Turn.seat s.next x = 0}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (cd : Writing p s)
    (room : Slot.boxes ≤ mailCount s)
    (run : Interval v y n N (fun _ => none)) :
    HeldOn v d x n (n+N) (fun _ => True) := by
  have chain : Series v y n N (fun _ => Act.keep) := by
    refine ⟨fun t e => ⟨run.era e.le,fun i b => ?_⟩⟩
    rw [run.2.2 t e i b]
    exact installs_idle
  exact rails h reads md cd room chain (fun _ _ _ => rfl)

theorem fitsBack (s : Level) (small : a < s.next.P) (u : Bool) :
    Fits s a (votedSlot u) (firstSlot s u) :=
  ⟨small,by cases u <;> decide,by cases u <;> decide,(firstFits s u).endAt⟩

def shifted (k : ℕ) := 0 < k ∧ k ≠ Slot.toUpdate 2

variable {y : Wave.Triple s} (run : SpanAt v y n ((bench p s).cycle u) (one p s u a))
include run

theorem inSpan :
    SpanAt v y n (60*s.next.Q) (fun i t =>
      if u then (visitAt p s i).nextSlice a t
      else Live.copy (spread s.next a Slot.refresh 0 t false)) := by
  apply run.start
  · change 60*(bench p s).s.Q ≤ (bench p s).cycle u
    unfold Visit.cycle;omega
  intro i t e
  exact ite_eq_left (show t < 60*(visitAt p s i).s.Q from e)

variable {root : Turn.seat s.next x = 0}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (cd : Writing p s)
    (room : Slot.boxes ≤ mailCount s)
include h reads md cd room

theorem receiveNext (step : a+1 < s.next.next.P) (b : u = true) :
    HeldOn v d x n (n+60*s.next.Q) shifted ∧
    tray v d x (n+60*s.next.Q) (Slot.toUpdate 2) (2*Live.span s.next) =
      field v d x n ⟨a+1,step⟩ := by
  subst u
  have g : Fits s.next (a+1) (Slot.toUpdate 2) (2*Live.span s.next) :=
    ⟨step,by decide,by decide,(fitsAt s.next).2.2⟩
  apply packOut h reads md cd room g
  apply (inSpan run).leg
  intro i t _
  exact ite_eq_left (show a+1 < (visitAt p s i).s.next.P from step)

theorem receiveEdge (stop : s.next.next.P ≤ a+1) (b : u = true) :
    HeldOn v d x n (n+60*s.next.Q) shifted ∧
    tray v d x (n+60*s.next.Q) (Slot.toUpdate 2) (2*Live.span s.next) =
      tray v d x n (Slot.received true) 0 := by
  subst u
  have r := inSpan run
  have eq (i : ℤ) (t : ℕ) :
      (visitAt p s i).nextSlice a t =
      if t < 40*s.next.Q then Live.copy (transferPair s.next (Slot.received true)
        (Slot.toUpdate 2) 0 (2*Live.span s.next) (Live.span s.next) t) else blank := by
    rw [Visit.nextSlice,ite_eq_right (show ¬a+1 < (visitAt p s i).s.next.P from stop.not_gt)]
    rfl
  have g : FromTo s.next (Slot.received true) (Slot.toUpdate 2) 0 (2*Live.span s.next) :=
    ⟨by decide,by decide,by decide,(fitsAt _).1,(fitsAt _).2.2⟩
  have p := moving h reads md cd room g
    ((r.start (40*s.next.Q) _ (by omega) (fun _ _ _ => rfl)).leg _ (by
      intro i t e
      simp only [ite_true,eq,e]))
  have dly := heldIdle h reads md cd room
    (r.legSegment (40*s.next.Q) (20*s.next.Q) (by omega) (fun _ => none) (by
      intro i t _
      simp only [ite_true,eq,ite_eq_right (not_lt.mpr (Nat.le_add_right _ _))]
      rfl))
  rw [show n+60*s.next.Q=n+40*s.next.Q+20*s.next.Q by omega]
  exact ⟨(p.1.limit (fun _ _ e => e.2)).next (dly.limit (fun _ _ _ => trivial)),
    (dly.lanes _ (by decide) trivial _ (fitsAt _).2.2).trans p.2⟩

theorem refresh (small : a < s.next.next.P) (b : u = false) :
    HeldOn v d x n (n+60*s.next.Q) (fun k => 0 < k ∧ k ≠ Slot.refresh) ∧
    tray v d x (n+60*s.next.Q) Slot.refresh 0 = field v d x n ⟨a,small⟩ := by
  subst u
  have g : Fits s.next a Slot.refresh 0 := ⟨small,by decide,by decide,(fitsAt _).1⟩
  exact packOut h reads md cd room g ((inSpan run).leg _ (by intro i t _;rfl))

end
end Gacs.Paper.Uniform.Live.Systematic.Repair
