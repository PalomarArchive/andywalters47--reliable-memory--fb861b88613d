module

public import Gacs.Paper.Frontier.DuetGermBand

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
open Fifteen Seventeen
namespace Ridge
variable {x X O Y : ℤ} {D : Bool} {p q : Time}

variable {τ : ℕ → Time}

namespace Sprout
open Time19.Chase
variable {n : ℕ}

def baseIdx (i : ℕ) (D : Bool) := if D then i else i-43
def flipIdx (D : Bool) (k : ℕ) := if D then k else 43-k

theorem flip {k : ℕ} (D : Bool) (l : k ≤ 43) : flipIdx D k ≤ 43 := by
  cases D <;> simp [flipIdx]; omega

theorem placeFlip (j : MachineStage g) (o : ℤ) (i : ℕ) (left : 700 < i)
    (D : Bool) {k : ℕ} (l : k ≤ 43) :
    (ray j.s (pitch j o (baseIdx i D)) true).place k =
      (ray j.s (pitch j o i) D).place (flipIdx D k) := by
  cases D
  · simp only [Locus.ray,pitch,Nineteen.place,baseIdx,flipIdx,Bool.false_eq_true,ite_false,
      Nat.cast_sub (by omega : 43 ≤ i),Nat.cast_sub l,sign,ite_true]
    ring
  · rfl

theorem past (run : Walk (g:=g) j X D w v 43 τ) (k : ℕ) (l : k ≤ 43) :
    τ 43 ≤ τ k := by
  induction l using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ k l ih => exact ih.trans (run.linked k l).1

theorem linkBack (run : Walk (g:=g) j X D w v 43 τ) (k : ℕ) (l : k < 43)
    (date : u ∈ Set.Ioc (τ (flipIdx D k)) (τ (flipIdx D (k+1)))) :
    (j.data ((ray j.s X D).place (flipIdx D (k+1))) u).kind ≠ .member := by
  cases D
  · simp only [flipIdx,Bool.false_eq_true,ite_false] at date ⊢
    rw [show 43-k=43-(k+1)+1 by omega] at date
    exact (run.linked (43-(k+1)) (by omega)).2 u ⟨date.1.le,date.2⟩
  · exact (date.1.not_ge (date.2.trans (run.linked k l).1)).elim

theorem stamped (row : cohort j.r j.h o t) (site : i < j.s.Q) :
    belonging j.A o (pitch j o i) t := by
  let z := pitch j o i
  have mem : (atCell j.A ⟨z,t⟩).kind = .member := (row.2 i site).2
  refine ⟨((Twelve.placed z _ (j.data z t).core.property).1 mem).symm.trans ?_,mem⟩
  have res : index (atCell j.A ⟨z,t⟩).toHead = (i:ℤ) := row.1.2 i site
  change z-index (atCell j.A ⟨z,t⟩).toHead*j.s.B = o
  rw [res]
  unfold z Cradle.Splice.pitch Nineteen.place
  ring

end Sprout

end Ridge

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

