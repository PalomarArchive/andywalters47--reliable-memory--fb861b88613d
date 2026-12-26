module

public import Gacs.Paper.Uniform.LiveRibbonEdge

/-! §19.11. Both shifts are budgeted, including the idle
pair on the final packet. Reading the new center from the old
right argument never uses data from the first shift. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.Repair
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z : ℕ}

variable {f : ℕ → Act} {u : Bool} {j₀ j₁ n₀ n₁ n₂ n₃ : ℕ} {ok : ℕ → Prop}


def safeLane (k : ℕ) := 0 < k ∧ k < 17

theorem startSide (w : Visit) (b : a+1 < w.s.next.P) (r : t < 40*w.s.Q) :
    w.slide a t = Live.copy (transferPair w.s (Slot.toUpdate 1)
      (Slot.toUpdate 0) (Live.span w.s) 0 (Live.span w.s) t) := by
  simp only [Visit.slide,ite_eq_right b.not_ge,Nat.div_eq_of_lt r,Nat.mod_eq_of_lt r,
    Nat.zero_mul,zero_add,one_mul]

theorem endSide (w : Visit) (b : a+1 < w.s.next.P) (r : t < 40*w.s.Q) :
    w.slide a (40*w.s.Q+t) = Live.copy (transferPair w.s (Slot.toUpdate 2)
      (Slot.toUpdate 1) (2*Live.span w.s) (Live.span w.s) (Live.span w.s) t) := by
  have one : (40*w.s.Q+t)/(40*w.s.Q) = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have eq : (40*w.s.Q+t)%(40*w.s.Q) = t := by
    rw [Nat.add_comm,Nat.add_mod_right,Nat.mod_eq_of_lt r]
  simp only [Visit.slide,ite_eq_right b.not_ge,one,eq,one_mul]

variable {y : Wave.Triple s}
    (run : SpanAt v y n ((bench p s).cycle true) (one p s true a))
include run

theorem turns :
    SpanAt v y (n+shiftAt (bench p s) true) (80*s.next.Q)
      (fun i t => (visitAt p s i).slide a t) :=
  run.piece _ _ _ le_rfl (fun i t _ => atShift (visitAt p s i) a t)

variable {root : Turn.seat s.next x = 0}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (cd : Writing p s)
    (room : Slot.boxes ≤ mailCount s)
include h reads md cd room

theorem rotate (step : a+1 < s.next.next.P) :
    let w := bench p s
    HeldOn v d x (n+shiftAt w true) (n+w.cycle true) safeLane ∧
    tray v d x (n+w.cycle true) (Slot.toUpdate 1) (Live.span s.next) =
      tray v d x (n+shiftAt w true) (Slot.toUpdate 2) (2*Live.span s.next) := by
  have r := turns run
  have g : FromTo s.next (Slot.toUpdate 1) (Slot.toUpdate 0) (Live.span s.next) 0 :=
    ⟨by decide,by decide,by decide,(fitsAt _).2.1,(fitsAt _).1⟩
  have l : FromTo s.next (Slot.toUpdate 2) (Slot.toUpdate 1) (2*Live.span s.next) (Live.span s.next) :=
    ⟨by decide,by decide,by decide,(fitsAt _).2.2,(fitsAt _).2.1⟩
  have f := moving h reads md cd room g
    ((r.start (40*s.next.Q) _ (by omega) (fun _ _ _ => rfl)).leg _
      (fun i _ e => startSide (visitAt p s i) step e))
  have w := moving h reads md cd room l
    (r.legSegment (40*s.next.Q) (40*s.next.Q) (by omega) _
      (fun i _ e => endSide (visitAt p s i) step e))
  have e : n+(bench p s).cycle true = n+shiftAt (bench p s) true+40*s.next.Q+40*s.next.Q := by
    change n+(shiftAt _ true+80*s.next.Q) = _;omega
  dsimp only
  rw [e]
  refine ⟨(f.1.limit ?_).next (w.1.limit ?_),?_⟩
  · unfold safeLane Slot.toUpdate;intros;omega
  · unfold safeLane Slot.toUpdate;intros;omega
  exact w.2.trans (f.1.lanes _ (by decide) (by decide) _ (fitsAt _).2.2)

theorem stand (last : s.next.next.P ≤ a+1) :
    HeldOn v d x (n+shiftAt (bench p s) true) (n+(bench p s).cycle true) safeLane := by
  have g := (turns run).leg (fun _ => none) (by
    intro i t _
    rw [Visit.slide,ite_eq_left (show (visitAt p s i).s.next.P ≤ a+1 from last)]
    rfl)
  rw [charged,ite_eq_left rfl,← Nat.add_assoc]
  exact (heldIdle h reads md cd room g).limit (fun _ _ _ => trivial)

end
end Gacs.Paper.Uniform.Live.Systematic.Repair
