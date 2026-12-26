module

public import Survey23.Debit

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


open Stage.RecoveryWindow


open Spread
variable {m : ℕ} {dir : Bool}


namespace Spine

variable {y : ℤ}

namespace Passage
open Seventeen.Locus

namespace Chain
namespace Interior

def made (j : MachineStage g) (o : ℤ) (a v : Time) (i : ℕ) (D : Bool) :=
  ∃ p, Taken j.A (siteAt (g:=g) j o i) (startRim j.s a) v o p v D

def paidBy (j : MachineStage g) (o : ℤ) (a u v : Time) (i k : ℕ) :=
  (i=k ∧ ¬onRow (g:=g) j o k u ∧ onRow (g:=g) j o (k+1) u ∧
    made (g:=g) j o a v k true) ∨
  (i=k+1 ∧ ¬onRow (g:=g) j o (k+1) u ∧ onRow (g:=g) j o k u ∧
    made (g:=g) j o a v (k+1) false)

theorem paidBy.unique {k₀ : ℕ} (p : paidBy (g:=g) j o a u v i k₀)
    (q : paidBy (g:=g) j o a u v n k₀) : i = n := by
  rcases p with ⟨rfl,_,yes,_⟩|⟨rfl,_,yes,_⟩ <;>
    rcases q with ⟨rfl,no,_,_⟩|⟨rfl,no,_,_⟩ <;> first | rfl | exact (no yes).elim

namespace Change
variable (C : Change (g:=g) j o a b u v)
include C

theorem award (h : i ∈ holes (g:=g) j o u \ holes (g:=g) j o v) :
    ∃ k ∈ edges (g:=g) j o a v \ edges (g:=g) j o a u, paidBy (g:=g) j o a u v i k := by
  obtain ⟨old,on⟩ := Finset.mem_sdiff.mp h
  obtain ⟨cap,absent⟩ := memHole.mp old
  have start : beginRim j.s a ≤ u :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num : (4:Time) ≤ 6600000000)
      zero_le) _).trans C.start
  obtain ⟨D,p,gift,prior,tie⟩ := C.steady.arrived (C.panel.lane _ cap) start
    C.next C.finish absent (by by_contra missed;exact on (memHole.mpr ⟨cap,missed⟩))
  cases D
  · cases i with
    | zero =>
      have way : aimed j.s o (siteAt (g:=g) j o 0) true 21 := by
        refine ⟨slot j.s 0,rfl,?_⟩
        have := reach_modulus j.s
        simp [innerAddr,slot,Twelve.center]
        omega
      exact Bool.noConfusion (direction (C.panel.lane _ cap) way le_rfl C.finish gift)
    | succ n =>
      rw [west] at prior
      refine ⟨n,Finset.mem_sdiff.mpr ⟨memLink.mpr ⟨by omega,reverse.mp (.inr (.inl tie))⟩,?_⟩,
        .inr ⟨rfl,absent,prior,p,gift⟩⟩
      exact fun link => absent (pair (memLink.mp link).2).2
  have hi : i < 500 := by
    by_contra! lower
    have way : aimed j.s o (siteAt (g:=g) j o i) false 21 := by
      refine ⟨slot j.s i,rfl,?_⟩
      have := reach_modulus j.s
      simp [innerAddr,slot,Twelve.center]
      omega
    exact Bool.noConfusion (direction (C.panel.lane _ cap) way le_rfl C.finish gift)
  rw [east] at prior
  refine ⟨i,Finset.mem_sdiff.mpr ⟨memLink.mpr ⟨hi,.inr (.inl tie)⟩,?_⟩,
    .inl ⟨rfl,absent,prior,p,gift⟩⟩
  exact fun link => absent (pair (memLink.mp link).2).1

/-- Count on one jump. Equality also classifies *each* gained
edge, since the injection from activations is then surjective. -/
theorem onChange :
    score (g:=g) j o a u ≤ score (g:=g) j o a v ∧
      (score (g:=g) j o a v = score (g:=g) j o a u →
        ∀ k ∈ edges (g:=g) j o a v \ edges (g:=g) j o a u,
          ∃ i, paidBy (g:=g) j o a u v i k) := by
  let F := holes (g:=g) j o u \ holes (g:=g) j o v
  let M := edges (g:=g) j o a v \ edges (g:=g) j o a u
  choose! f mf proof using fun i (z : i ∈ F) => C.award z
  have into : Set.MapsTo f (↑F) (↑M) := fun i h => mf i h
  have inj : Set.InjOn f (↑F) := by
    intro i hi k hk eq
    exact (proof i hi).unique (eq.symm ▸ proof k hk)
  have pay := Finset.card_le_card_of_injOn f into inj
  have lost := C.losses
  have sums :
      score (g:=g) j o a u + M.card +
        (holes (g:=g) j o v \ holes (g:=g) j o u).card =
      score (g:=g) j o a v + F.card +
        (edges (g:=g) j o a u \ edges (g:=g) j o a v).card := by
    let E := edges (g:=g) j o a
    let H := holes (g:=g) j o
    have a₁ := Finset.card_sdiff_add_card_inter (E u) (E v)
    have a₂ := Finset.card_sdiff_add_card_inter (E v) (E u)
    have b₁ := Finset.card_sdiff_add_card_inter (H u) (H v)
    have b₂ := Finset.card_sdiff_add_card_inter (H v) (H u)
    rw [Finset.inter_comm] at a₂ b₂
    unfold score M F
    unfold E at a₁ a₂
    unfold H at b₁ b₂
    omega
  refine ⟨by omega,fun eq k hin => ?_⟩
  obtain ⟨i,hi,rfl⟩ := Finset.surjOn_of_injOn_of_card_le f into inj (by omega) hin
  exact ⟨i,proof i hi⟩

end Change

end Interior
end Chain

end Passage

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
