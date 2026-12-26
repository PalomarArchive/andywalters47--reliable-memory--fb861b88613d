module

public import Gacs.Paper.Uniform.LiveParityParallel

/-! §§19.1,19.11. Ordinary complement preparation
reads exactly the old low lane at every active address. Its
scalar part ends with Rand. Extra scalar digits are padded
with zero. The designated source is untouched on every call. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {k i t r : ℕ}

open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open scoped Classical Template.Eval
namespace Pulse.BusRun
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {D : Seed s}
    {x : ℤ} {z : ℕ} {y : Wave.Triple s}

variable {src dst start : ℕ}
def term (s : Level) (j : Lane s) (i src : ℕ) :=
  match j with
  | .wide _ => Act.copy (none,Live.low src)
  | .narrow => if i ≤ Desk.stem Access.fixed s.next then Act.copy (none,Live.low src)
      else Act.fill false

def inputBit (j : Lane s) (i : ℕ) (value : Bool) :=
  match j with
  | .wide _ => value
  | .narrow => if i ≤ Desk.stem Access.fixed s.next then value else false

theorem before (codec : p.codec = Syntax.program)
    (u : dst < 30) (age : t < 2*s.next.Q) (j : Lane s) :
    entry p (head s.next .complement (whole src) dst i t) j =
      write Header.prepared (term s j i src) := by
  rw [heading (input:=whole src) codec (Or.inl u) (show scalarKind .complement from Or.inl rfl)
    j i t,Syntax.execute,ite_eq_left (show t < 2*(Header.atLevel s.next dst).N from age)]
  cases j <;> simp only [head,prep,Syntax.prepareWide,Syntax.prepareNarrow,
    Syntax.preparedBit,Syntax.stop,Scope.number,whole,Track.slot,Int.toNat_natCast,ite_true,
    show ¬(0:ℕ)=6 by decide,ite_false,term]
  rfl

variable (c : Funded v (task y)) (cap : Slot.boxes ≤ mailCount s)
    (codec : p.codec = Syntax.program)
    (l : src < 30) (h : dst < 30)
    (req : callsAt v D x start (head s.next .complement (whole src) dst))
include c cap codec l h req

theorem prepare (j : Lane s) (b : i < s.next.Q)
    (beginAt : start ≤ Desk.Wave.count s.next i t)
    (stopAt : Desk.Wave.count s.next i t < endAge s.next start) :
    let x₀ := bank v D x j
    x₀ (t+1) i (Live.low src) = x₀ t i (Live.low src) ∧
      x₀ (t+1) i Header.prepared = inputBit j i (x₀ t i (Live.low src)) := by
  dsimp only
  have g : Desk.Wave.count s.next i t-start < 2*s.next.Q := by unfold endAge at stopAt;omega
  obtain ⟨cl,pay⟩ := req i b t beginAt (by
    unfold endAge at stopAt;simp only [fee,Visit.code];omega)
  have e := before (i:=i) (src:=src) codec h g j
  have diff : Live.low src ≠ Header.prepared := by
    simp only [Live.low,Header.prepared,Slot.box,Bool.toNat_false];omega
  have use (k : ℕ) (u : own k) :
      bank v D x j (t+1) i k = actBit (source (bank v D x j t) i)
        (bank v D x j t i k) ((write Header.prepared (term s j i src)).action k) := by
    rw [← e]
    refine single c cl pay cap u j (by rw [e];rfl) ?_ (fun _ _ q => Scope.noConfusion q)
    rw [e]
    by_cases z : k = Header.prepared
    · rw [z,written]
      have r : legal i (none,Live.low src) := ⟨bound (low l),by simp⟩
      cases j with
      | wide _ => exact r
      | narrow => simp only [term]; split; exact r;trivial
    rw [other _ z];trivial
  rw [use _ (low l),use _ (show own Header.prepared by unfold own Header.prepared;omega),
    other _ diff,written,actBit]
  cases j with
  | wide _ => exact ⟨rfl,rfl⟩
  | narrow => simp only [term,inputBit];split <;> exact ⟨trivial,rfl⟩


end Pulse.BusRun

end
end Gacs.Paper.Uniform.Live.Parity

