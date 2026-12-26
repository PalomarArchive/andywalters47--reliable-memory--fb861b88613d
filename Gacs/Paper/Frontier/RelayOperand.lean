module

public import Gacs.Paper.Frontier.RelaySchedule

/-! Any interior contact used by the §19.3 job sees the actual
neighbour. A computed fault-free history is sufficient. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Loading.Adj
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section
open Fourteen Fifteen Stage Stage.Ballot

open Caller.Field
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {lo hi u t : Time} {pivot i k : ℕ}
    {r : Fin 3} {d : Bool}

def visibleRead (I : Ten.Input View) (x : Ref) : Bool :=
  if absent (fun b => (I.side b).head.live) x then false else lines (atSide I x.1) x.2

def tag (d : Bool) (x : j.L.S) := (Caller.bank a.frame j.n x).narrow (rowRail d)
def wire (d : Bool) (x : j.L.S) := (Caller.bank a.frame j.n x).narrow (Live.Ribbon.arg d)

theorem addressed (p : Passage j o lo hi pivot r) (on : i < j.s.Q) (tm : t ∈ Set.Icc lo hi)
    (b : Bool) (l : b = false → 0 < i) (h : RelayVote.here i b < j.s.Q) :
    (readAt a j (point j o i) t).side b = atPitch a j o t (RelayVote.here i b) := by
  let x := point j o i
  have eq : Gap15.near j.A x b = point j o (RelayVote.here i b) := by
    cases b
    · have e := l rfl
      cases i with
      | zero => omega
      | succ i => exact (j.pitch_next o i).2
    exact (j.pitch_next o i).1
  have row := p.strip.rows t tm
  have live : member j.A (Gap15.near j.A x b) t := by rw [eq];exact (row.2.2 _ h).2
  have m := (show (readAt a j (point j o i) t).side b = j.h (Gap15.near j.A x b) t from j.raw_at (row.2.2 _ on).2 live (p.strip.safe i on _ tm))
  rw [eq] at m
  exact m

def aligned (I : Ten.Input View) (o : ℤ) (i : ℕ) (t : Time) :=
  I.center.old = Caller.bank a.frame j.n (atPitch a j o t i) ∧
  ∀ b, (b = false → 0 < i) → RelayVote.here i b < j.s.Q →
    Caller.Field.seen (I.side b) (Caller.bank a.frame j.n (atPitch a j o t (RelayVote.here i b)))

theorem capture (p : Passage j o lo hi pivot r) (on : i < j.s.Q) (tm : t ∈ Set.Icc lo hi)
    {I : Ten.Input View} (localSide : I.center.old = Caller.bank a.frame j.n (atPitch a j o t i))
    (side : ∀ b, (j.cell ((readAt a j (point j o i) t).side b)).2.kind = .member →
      Caller.Field.seen (I.side b) (Caller.bank a.frame j.n ((readAt a j (point j o i) t).side b))) :
    aligned a j I o i t := by
  refine ⟨localSide,?_⟩
  intro b l h
  specialize side b
  rw [addressed a j p on tm b l h] at side
  exact side (((p.strip.rows t tm).2.2 _ h).2)

theorem gated {I : Ten.Input View} (d : Bool) (on : i < j.s.Q) (h : aligned a j I o i t) :
    actBit (visibleRead I) (I.center.old.narrow (Live.Ribbon.arg d)) (RelayVote.gate j.s.Q i k (rowRail d) (Live.Ribbon.arg d)) =
    actBit (RelayVote.read (rowRail d) (laneAt j o (tag a j d)) (laneAt j o (wire a j d)) i t)
      (laneAt j o (wire a j d) i t) (RelayVote.gate j.s.Q i k (rowRail d) (Live.Ribbon.arg d)) := by
  have g : visibleRead I (none,rowRail d) = laneAt j o (tag a j d) i t := by
    change lines I.center (rowRail d) = _
    rw [lines,h.1]; cases d <;> rfl
  have old : visibleRead I (none,Live.Ribbon.arg d) = laneAt j o (wire a j d) i t := by
    change lines I.center (Live.Ribbon.arg d) = _
    rw [lines,h.1]; cases d <;> rfl
  have nxt (b : Bool) (l : b = false → 0 < i) (r' : RelayVote.here i b < j.s.Q) :
      visibleRead I (some b,Live.Ribbon.arg d) = laneAt j o (wire a j d) (RelayVote.here i b) t := by
    have e := h.2 b l r'
    simp only [visibleRead,absent,Option.any,e.1,Bool.not_true, Bool.false_eq_true,ite_false]
    change lines (I.side b) (Live.Ribbon.arg d) = _
    rw [lines,e.2]; cases d <;> rfl
  have left (l : 0 < i) := nxt false (fun _ => l) (by unfold RelayVote.here;simp;omega)
  have right (h₀ : i+1 < j.s.Q) := nxt true (by simp) h₀
  have size := (stages j.s).1
  unfold RelayVote.gate
  dsimp only
  split_ifs <;> simp only [actBit,g,old]
  all_goals try rw [left (by omega)]
  all_goals try rw [right (by omega)]
  all_goals cases d <;> rfl

end
end Gacs.Paper.Frontier.WorkBand.Loading.Adj