module

public import Ports.Door
public import Alternating23.Middle
public import Sunrise23.Owner

/-! CLAUDE_1, 23 December 2026. §§8.4, 19.4, 20.2. One common early date for a struck work period. The closed latches
need not have heard both neighbours at the same time. It is enough that, at four ordered early dates, they match first
one side, then the other, then again the first and the other: a side of a guarded trapezoid changes too rarely to spoil
all three overlaps. The dates may lie on either side of the strike, and none of them has to be undamaged. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Deposit
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Parity.Height
open Stage Stage.Ballot Stage.Pending Shelter
open Cradle.Glass Duet Duet.Any Loading Live.Recover
open scoped Classical
noncomputable section
set_option maxRecDepth 4500
set_option maxHeartbeats 3200000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
  {q : Six.Schedule (completed e).window} {scar : Fin 2 → ℕ} {a b c d t : Time} {k : Bool}

/-- The closed latches of the surviving columns hold what the neighbour on side `k` showed at date `t`. -/
def Heard (e : j.Task) (q : Six.Schedule (completed e).window) (scar : Fin 2 → ℕ) (k : Bool) (t : Time) : Prop :=
  ∃ ink, Duet.conforms (s:=j.s) (Ribbon.receiver305 g).scale scar ink ∧
    Duet.Any.Taped (completed e).window q scar k ink ∧
    let raw := Ribbon.readBand ((Ribbon.receiver305 g).headerWidth j.n) Slot.util ink
    let x := MailTime.momentInput g j e t
    ((j.paints (x.side k) raw ∧ Duet.Any.Tagged (completed e).window q k (x.adjacent k)) ∨
      (¬seenLetter j.U.L raw ∧ ¬seenLetter j.U.L (x.side k)))

theorem Heard.transfer (h : Heard e q scar k a) (eq : Alternating23.raw e k a = Alternating23.raw e k b) :
    Heard e q scar k b := by
  have letter : (MailTime.momentInput g j e a).side k = (MailTime.momentInput g j e b).side k := congrArg Prod.fst eq
  have tag : (MailTime.momentInput g j e a).adjacent k = (MailTime.momentInput g j e b).adjacent k :=
    congrArg Prod.snd eq
  obtain ⟨ink,code,tape,seen⟩ := h
  refine ⟨ink,code,tape,?_⟩
  dsimp only at seen ⊢
  rwa [← letter,← tag]

theorem Heard.both (cols : Duet.Any.Columns (completed e).window q scar) (one : Heard e q scar k t)
    (two : Heard e q scar (!k) t) : Banked e q t := by
  refine ⟨scar,cols,fun d => ?_⟩
  rcases show d = k ∨ d = (!k) by cases d <;> cases k <;> decide with h|h
  · exact h.symm ▸ one
  exact h.symm ▸ two

/-- One reading of one side: what stands in the open registers of a column at the end of a sample. -/
structure Take where
  digit : ℕ → Bool → Bool → Bool
  tag : ℕ → Bool → Bool

/-- A sample is truthful for side `k` at date `t` if, on the columns that live through, it holds a readable letter
which is the one the neighbour shows at `t`, with its contact bit, or an unreadable one while there is no neighbour. -/
def Take.truthful (z : Take) (e : j.Task) (q : Six.Schedule (completed e).window) (scar : Fin 2 → ℕ) (k : Bool)
    (t : Time) : Prop :=
  ∃ ink, Duet.conforms (s:=j.s) (Ribbon.receiver305 g).scale scar ink ∧
    (∀ p : Fin (checks j.s+8), Twenty.outside scar p.val →
      ∀ m : Fin (RS.width (degree j.s (Ribbon.receiver305 g).degree)),
        z.digit (posAt j.s (Ribbon.receiver305 g).degree p m) k (laneAt j.s p) =
          ink (posAt j.s (Ribbon.receiver305 g).degree p m) (Slot.box Slot.util (laneAt j.s p))) ∧
    let raw := Ribbon.readBand ((Ribbon.receiver305 g).headerWidth j.n) Slot.util ink
    let x := MailTime.momentInput g j e t
    ((j.paints (x.side k) raw ∧ ∀ i, Duet.Any.Column (completed e).window q i → z.tag i k = x.adjacent k) ∨
      (¬seenLetter j.U.L raw ∧ ¬seenLetter j.U.L (x.side k)))

/-- The latches of all columns that live through are closed, and hold this sample. -/
def Take.kept (z : Take) (e : j.Task) (q : Six.Schedule (completed e).window) : Prop :=
  ∀ i, Duet.Any.Column (completed e).window q i → ∃ v, Duet.Any.Closed (completed e).window q i v ∧ ∀ k,
    (∀ lane, Post.digit j e.x i v k lane = z.digit i k lane) ∧ ((Post.memory j e.x i v).latch.port k).adj = z.tag i k

theorem Take.truthful.heard {z : Take} (cap : captures j.r j.h e.x e.u)
    (cols : Duet.Any.Columns (completed e).window q scar) (keep : z.kept e q) (ok : z.truthful e q scar k t) :
    Heard e q scar k t := by
  obtain ⟨ink,code,same,seen⟩ := ok
  refine ⟨ink,code,fun p out m => ?_,seen.imp (fun h => ⟨h.1,?_⟩) id⟩
  · obtain ⟨v,shut,hold⟩ := keep _ (cols p out m)
    exact ⟨v,shut,((hold k).1 _).trans (same p out m)⟩
  refine (Duet.Any.two_columns q cap).imp fun i c => ?_
  obtain ⟨v,shut,hold⟩ := keep i c
  exact ⟨c,v,shut,(hold k).2.trans (h.2 i c)⟩

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Deposit
