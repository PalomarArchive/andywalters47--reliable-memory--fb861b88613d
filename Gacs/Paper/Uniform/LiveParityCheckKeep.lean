module

public import Gacs.Paper.Uniform.LiveLane23
public import Gacs.Paper.Uniform.LiveParityCheckLow

/-! §19.1. Every recheck preserves unrelated watched registers, from all physical calls. Includes both stored adjacency arguments outside the wide bank. -/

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

open Pulse Pulse.BusRun Systematic.Repair
variable {p : Plan} {m : ℕ} {V : Literal p m} {s : Level} {D : Seed s}
    {x : ℤ} {z r : ℕ} {y : Wave.Triple s}

theorem headers (U : Need) (ok : Height.Scale U.level.plan r)
    (a : U.addr.toNat < U.level.Q) (q : scalarKind U.scope) (e : U.decode = false)
    (d : U.output.slot < 30 ∨ U.output.slot = drawSlot) (u : away k U.output.slot) :
    clearAt (Syntax.program U).wide k ∧ clearAt (Syntax.program U).narrow k := by
  have n := release U e d
  have w : Syntax.header U := by
    unfold Syntax.header
    rcases q with h|h|h <;> rw [h] <;> decide
  simp only [Syntax.program,Syntax.narrow,Syntax.broad,ite_eq_right n,ite_eq_left w,
    Syntax.wideHeader,Syntax.narrowHeader]
  exact ⟨silentOn ok a d _ u (prepared U u).1,silentOn ok a d _ u (prepared U u).2⟩

private theorem spare {U : Need} (c : Funded V (task y)) (cap : Slot.boxes ≤ mailCount s)
    (b : Systematic.watch k)
    (cl : Turn.rowAt D.paint (Turn.Powered.controls (D.line V t)) t)
    (q : BusRun.Issued p (D.site V x t i).blur U) (np : ∀ b, U.scope ≠ .payload b) (j : Lane s)
    (ownWide : (∀ bit, j = .wide bit → k < 60)) (f : clearAt (BusRun.entry p U j) k) :
    BusRun.bank V D x j (t+1) i k = BusRun.bank V D x j t i k := by
  by_cases w : Pulse.own k
  · rw [BusRun.single c cl q cap w j f.2.1 (by rw [f.2.2];trivial) (fun _ => np),f.2.2];rfl
  cases j with
  | wide bit => exact (w (Or.inl (ownWide bit rfl))).elim
  | narrow =>
    let Z := (D.site V x t i).blur
    have g : clearAt (Gacs.Paper.Uniform.Live.Deck23.lanesOf Z.s (Access.pre Z) {}) k :=
      ⟨(Gacs.Paper.Uniform.Live.Deck23.mailOnly _ _).1,Gacs.Paper.Uniform.Live.Deck23.silent _ _ b⟩
    obtain ⟨o,eq,nil,act⟩ := q.rail np
    have z := act k g f.2.1
    have still : o.action k = .keep := z.2.trans f.2.2
    have v' := (Seed.returned cl x i c).narrow k
      (by unfold Ribbon.count;unfold Systematic.watch at b;omega)
    refine v'.trans ?_
    rw [eq]
    simp only [weave,b.stored,Bool.not_true,Bool.false_eq_true,ite_false,nil,z.1,still]
    rfl

variable {src dst start : ℕ} (c : Funded V (task y)) (cap : Slot.boxes ≤ mailCount s)
    (ok : Height.Scale s.plan r) (codec : p.codec = Syntax.program)
    (h : dst < 30)
    (req : callsAt V D x start (BusRun.head s.next .complement (whole src) dst))
include c cap ok codec h req

theorem checkKept (b : i < s.next.Q) (j : Lane s) (d : Systematic.watch k)
    (u : away k dst) (ownWide : ∀ bit, j = .wide bit → k < 60) :
    BusRun.bank V D x j (date s.next i (start+Pulse.fee s.next)) i k =
      BusRun.bank V D x j (date s.next i start) i k := by
  apply Pulse.steady _ (by unfold date;omega)
  intro t a l
  obtain ⟨cl,hit⟩ := req i b t (by unfold Wave.count;unfold date at a;omega)
    (by unfold Wave.count;unfold date at a l;omega)
  apply spare c cap d cl hit (fun _ q => Scope.noConfusion q) j ownWide
  have f := headers (BusRun.head s.next .complement (whole src) dst i
    (Wave.count s.next i t-start)) ok (by simp only [BusRun.head,Int.toNat_natCast];exact b)
    (Or.inl rfl) rfl (Or.inl h) u
  cases j <;> rw [BusRun.entry,codec]
  · exact f.2
  exact f.1


end Warp

end
end Gacs.Paper.Uniform.Live.Parity

