module

public import Gacs.Paper.Frontier.DuetFaceStable

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

variable {s : Six.Schedule (completed e).window} {d f : ℕ}
variable {scar : Fin 2 → ℕ}

open Seventeen.Locus Gap15 Cradle.Splice

open Stage.Doom
variable {a b c w z : Time}

open Cradle Cradle.Glass Ribbon Start.LiftSlot RS
variable {o : ℤ} {dye : Bool}

variable {y : ℤ} {l : Fin 3}

namespace FirstInk
variable {x X : ℤ} {p q : Time} {n : ℕ}

open Ridge Ridge.Barrier
variable {O : ℤ} {D : Bool}

def heldFace (j : MachineStage g) (o : ℤ) (w : Time) (k : ℕ) :=
  atCell j.A ⟨pitch j o k,w⟩

theorem facePair {s : Level} {X Y : Cell s} (funds : funded s)
    (left : Mature X (lossJ s)) (right : Mature Y (lossJ s))
    (link : siblings X Y true) : sameWork X Y true := by
  apply link.2.2.1.resolve_right
  intro split
  have big := funds.cover
  have h₀ := left.age
  have h₁ := right.age
  rcases split.crossing with ⟨_,g⟩|⟨_,g⟩ <;> unfold cutPair at g <;> omega

/-- A staggered observation per edge suffices for the addresses and
the germ/non-germ split at a single date. -/
theorem stampedEdge (survey : Survey j o a w) (warm : a+267*j.s.high < w)
    (vote : Cradle.Splice.Voted j o a w dye) (on : i+1 < j.s.Q) :
    let c := heldFace (g:=g) j o w
    (c (i+1)).addr.val = (c i).addr.val + 1 ∧
    ((c i).kind = .germ ↔ (c (i+1)).kind = .germ) ∧
    ∃ v ≤ w, w ≤ v+266*j.s.high ∧
      siblings (atCell j.A ⟨pitch j o i,v⟩) (atCell j.A ⟨pitch j o (i+1),v⟩) true := by
  have lo := Nat.lt_of_succ_lt on
  have funds := Sprout.funds j
  obtain ⟨col,seen⟩ := survey.site (l:=i) (by unfold innerAddr;omega)
  have mark : Watched j (pitch j o i) o a w :=
    ⟨(vote i lo).1.1,col,seen,(survey i lo).span⟩
  rw [show a+267*j.s.high = a+j.s.high+266*j.s.high by ring] at warm
  obtain ⟨z,eq⟩ := exists_add_of_le (le_add_self.trans warm.le : 266*j.s.high ≤ w)
  rw [add_comm] at eq
  have start : a+j.s.high < z := lt_of_add_lt_add_right (warm.trans_le eq.le)
  obtain ⟨v,bound,pair⟩ := mark.forward funds on start eq.symm le_rfl
  have prev := start.trans_le bound.1
  have late := prev.trans_le bound.2
  obtain ⟨lhs,_,⟨holdL⟩⟩ := (vote i lo).1.1 v prev bound.2
  obtain ⟨rhs,_,⟨holdR⟩⟩ := (vote _ on).1.1 v prev bound.2
  have same := facePair funds lhs rhs pair
  obtain ⟨g₁,x₁⟩ := faceStable j holdL ((vote i lo).1.1 w late le_rfl).1.former
  obtain ⟨g₂,x₂⟩ := faceStable j holdR ((vote _ on).1.1 w late le_rfl).1.former
  dsimp only [heldFace]
  refine ⟨?_,?_,v,bound.2,eq.le.trans (add_le_add_left bound.1 _),pair⟩
  · rw [←x₁,←x₂]
    exact same.2.1
  rw [←g₁,←g₂]
  exact same.2.2.1

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

