module

public import Gacs.Paper.Frontier.WorkBandSixPasses
public import Gacs.Paper.Frontier.Receiver

/-! §19.5. After all Legalize votes, the later input copies, output encoder, adjacency reads and randomization all preserve both rails of the three sources. The decoder is the actual corrected program. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Fourteen Fifteen
open Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}


namespace Cycle
open Stage.Pending Loading


open Live.Parity.Height Live.Recover
open scoped Control
variable {installed : Literal (Receiver.plan 305) 128} {g : Goal} {K : ℕ}
    (a : Assembly.Sized g K installed) {δ : ℝ} (j : Stage a.design δ)
    (b : Stretch j o lo hi pivot)

namespace Legal
variable {d : ℕ} {c : ℕ → ℕ → Time} {h : Fin 6} {u' : Fin 3}

open Pulse

theorem otherOutput {dst t : ℕ} {scope : Scope} {input : Track}
    (site : i < j.s.Q) (small : k < 8) (kind : scope = .result ∨ scope = .random)
    (slot : (5 ≤ dst ∧ dst ≤ 7) ∨ dst = drawSlot) :
    silentAt Receiver.program
      ((localVisit j.s i).work scope false input (whole dst) t) k := by
  let u := Need.mk j.s i t scope false input (whole dst)
  have sep : Warp.away k dst := by
    simp only [Warp.away,Live.low,Live.high,Slot.box,Bool.toNat_true,
      Bool.toNat_false,Systematic.relay,Slot.work]
    unfold drawSlot Slot.work at slot;omega
  have low : dst < 30 ∨ dst = drawSlot := slot.imp_left fun e => by omega
  have good := (Warp.headers u a.scale (by
    change (i:ℤ).toNat < j.s.Q;simpa using site) (Or.inr kind) rfl low sep).2
  refine ⟨rfl,rfl,?_⟩
  have no : ¬ Receiver.pending u := fun h => Bool.false_ne_true h.2.1
  have clear : Systematic.quiet (Receiver.program u).narrow k := by
    have standard : u.scope.number ≠ 7 := by rcases kind with h|h <;> simp [u,h,Scope.number]
    rw [Receiver.program,Receiver.narrow,ite_eq_right no,ite_eq_right standard,RelayVote.direct,
      ite_eq_right (show u.scope.number ≠ 3 by rcases kind with h|h <;> simp [u,h,Scope.number]),
      ite_eq_right (show u.scope.number ≠ 4 by rcases kind with h|h <;> simp [u,h,Scope.number])]
    exact ⟨good.2.1,good.2.2⟩
  change Systematic.quiet (scalarJob u (Receiver.program u).narrow) k
  rcases kind with h|h <;> subst scope <;> exact clear

theorem otherReader {src dst t : ℕ} (site : i < j.s.Q) (small : k < 8)
    (valid : src < 30) (lo : 8 ≤ dst) (cost : dst < 30) :
    silentAt Receiver.program ((localVisit j.s i).comp true src dst t) k := by
  have free := Ribbon.clockQuiet (t:=t) a.scale a.width (a.headerWidth j.n)
    valid cost site (Or.inl (by omega : k < 80)) (by omega : k ≠ 2*dst)
  exact ⟨rfl,rfl,free.1.2.2 _,free.2⟩

theorem otherSide {s : Level} (i t : ℕ) (side : Bool) (small : k < 8) :
    silentAt Receiver.program ((localVisit s i).work (.adjacent side) true
      (.adjacency side) (.adjArgument side) t) k := by
  refine ⟨rfl,rfl,?_⟩
  let z : Need := ⟨s,i,t,.adjacent side,true,.adjacency side,.adjArgument side⟩
  change Systematic.quiet (Receiver.narrow z) k
  have off : ¬ Receiver.pending z := by
    intro e; have h := e.1;cases side <;> contradiction
  have standard : z.scope.number ≠ 7 := by cases side <;> simp [z, Scope.number]
  rw [Receiver.narrow,ite_eq_right off,ite_eq_right standard,RelayVote.direct]
  cases side <;> interval_cases k <;> exact ⟨rfl,rfl⟩

end Legal
end Cycle

end
end Gacs.Paper.Frontier.WorkBand
