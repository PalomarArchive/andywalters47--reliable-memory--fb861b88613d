module

public import Gacs.Paper.Uniform.LiveParityCases
public import Gacs.Paper.Uniform.LiveParityRand
public import Gacs.Paper.Uniform.LiveQuietBase

/-! §19.1. In-range header instruction at every tick, including inactive tails. All ops are local gates. Outside the specified destination, check scratch and staging registers, both buses are untouched. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section


open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open scoped Classical Template.Eval
namespace Warp
open Systematic
variable {v : Visit} {i j t n b k : ℕ}

open Pulse Pulse.BusRun
variable {p : Plan} {m : ℕ} {V : Literal p m} {s : Level} {D : Seed s}
    {x : ℤ} {z r : ℕ} {y : Wave.Triple s}

def away (k dst : ℕ) :=
  (k < 80 ∨ 98 < k) ∧ k ≠ Systematic.relay ∧ k ≠ Live.low dst ∧ k ≠ Live.high dst

theorem kept {a : Parity.Shape} {lo : ℕ} (a₀ : Paid s a lo (Pulse.fee s))
    (pos : i < s.Q) (l : k < 80 ∨ 98 < k) (d : k ≠ lo) (d' : k ≠ a.dst)
    (e : z < a.duration) : clearAt (a.phase lo z i) k := by
  have ok := dedicated a₀.toDedicated z i (show i < a.N by rw [a₀.size];exact pos)
  refine ⟨ok.1.1,ok.1.2.2 _,?_⟩
  by_cases u : k < Slot.boxes
  · have sep : Shape.Safe k := by
      simp only [Shape.Safe,vacant,held,Parity.ready,Parity.left,result]
      omega
    unfold Shape.phase thenJob
    split
    · exact Parity.other _ d
    exact Shape.off sep (Or.inl d') _ (by unfold Shape.duration at e; omega)
  by_contra h
  exact u (Pulse.bound (ok.2 k h).1)

theorem silentOn {dst : ℕ} {pre : Orders} (ok : Height.Scale s.plan r)
    (l : i < s.Q) (a : dst < 30 ∨ dst = drawSlot) (z : ℕ)
    (u : away k dst) (c : clearAt pre k) :
    clearAt (Syntax.execute (Header.atLevel s dst) (Live.low dst) z i pre) k := by
  have o : Paid s (Header.atLevel s dst) (Live.low dst) (Pulse.fee s) := by
    rcases a with b|rfl
    · exact Pulse.header ok b
    exact Pulse.draw ok
  unfold Syntax.execute
  split
  · exact c
  dsimp only
  split
  next e => exact kept o l u.1 u.2.2.1 u.2.2.2 e.2
  exact ⟨rfl,rfl,rfl⟩

theorem prepared (U : Need) (u : away k U.output.slot) :
    clearAt (Syntax.prepareWide U) k ∧ clearAt (Syntax.prepareNarrow U) k := by
  have h : k ≠ Header.prepared := by have := u.1;unfold Header.prepared;omega
  have n : k ≠ Systematic.relay := u.2.1
  constructor
  · exact ⟨rfl,rfl,Parity.other _ h⟩
  unfold Syntax.prepareNarrow
  split
  · simp only [clearAt,Orders.act,ite_eq_right h]
    exact ⟨rfl,rfl,Parity.other _ n⟩
  exact ⟨rfl,rfl,Parity.other _ h⟩


end Warp

end
end Gacs.Paper.Uniform.Live.Parity

