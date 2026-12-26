module

public import Gacs.Paper.Uniform.LiveParityCalendar

/-! §19.1. Specialization to the single fixed codec.
Each payload half activates only the wide bus. The header,
result and random contribution activate both buses and share
all address and parity clocks. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}

open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open scoped Classical Template.Eval
namespace Pulse.BusRun
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {D : Seed s}
    {x : ℤ} {z : ℕ} {y : Wave.Triple s}

def piece (s : Level) (A src dst : ℕ) (b : Bool) (i t : ℕ) : Need :=
  ⟨s,i,t,.payload b,false,.bank src A,.bank dst A⟩

def head (s : Level) (q : Scope) (input : Track) (dst i t : ℕ) : Need :=
  ⟨s,i,t,q,false,input,whole dst⟩

def scalarKind (q : Scope) := q = .complement ∨ q = .result ∨ q = .random

variable {A src dst : ℕ} {q : Scope} {input : Track}

theorem release (U : Need) (e : U.decode = false)
    (u : U.output.slot < 30 ∨ U.output.slot = drawSlot) : ¬ Syntax.preserve U := by
  simp only [Syntax.preserve,e,Slot.inner,Bool.toNat_false,Bool.toNat_true,
    Bool.false_eq_true,drawSlot,Slot.work] at *
  rintro (h|h|h) <;> first | contradiction | omega

theorem pay (v : p.codec = Syntax.program) (d : dst < 30) (b : Bool)
    (bit : Fin (Seed.width s)) :
    begins (piece s.next A src dst b) (.wide bit) p ((Height.staging s.next A src dst).table b)
      (Live.low dst) (fun _ _ => {}) := by
  intro i t
  let U := piece s.next A src dst b i t
  have e : ¬Syntax.preserve U := release _ rfl (Or.inl d)
  have u : ¬Syntax.header U := by simp only [Syntax.header,U,piece]; cases b <;> decide
  have l : Syntax.payload U := by simp only [Syntax.payload,U,piece]; cases b <;> decide
  have j : Syntax.isRight U = b := by cases b <;> rfl
  change (p.codec U).wide = _
  rw [v,Syntax.program,Syntax.broad,ite_eq_right e,ite_eq_right u,ite_eq_left l]
  change Syntax.wideCall U = _
  rw [Syntax.wideCall,Syntax.broadFrame,j]
  simp only [U,piece,Track.start,Track.slot,Int.toNat_natCast]

def prep (j : Lane s) (U : Need) :=
  match j with
  | .narrow => Syntax.prepareNarrow U
  | .wide _ => Syntax.prepareWide U

theorem heading (v : p.codec = Syntax.program) (d : dst < 30 ∨ dst = drawSlot)
    (e : scalarKind q) (j : Lane s) :
    begins (head s.next q input dst) j p (Header.atLevel s.next dst)
      (Live.low dst) (fun i t => prep j (head s.next q input dst i t)) := by
  intro i t
  let U := head s.next q input dst i t
  have f : ¬ Syntax.preserve U := release _ rfl d
  have u : Syntax.header U := by
    simp only [Syntax.header,U,head]
    rcases e with rfl|rfl|rfl <;> decide
  have a (o : Orders) : scalarJob U o = o := by
    rcases e with rfl|rfl|rfl <;> rfl
  change entry p U j = Syntax.execute _ _ _ _ (prep j U)
  cases j with
  | narrow =>
    rw [entry,a,v]
    change Syntax.narrow U = _
    rw [Syntax.narrow,ite_eq_right f,ite_eq_left u]
    simp only [Syntax.narrowHeader,prep,U,head,whole,Track.slot,Int.toNat_natCast]
  | wide bit =>
    rw [entry,v]
    change Syntax.broad U = _
    rw [Syntax.broad,ite_eq_right f,ite_eq_left u]
    simp only [Syntax.wideHeader,prep,U,head,whole,Track.slot,Int.toNat_natCast]


end Pulse.BusRun

end
end Gacs.Paper.Uniform.Live.Parity

