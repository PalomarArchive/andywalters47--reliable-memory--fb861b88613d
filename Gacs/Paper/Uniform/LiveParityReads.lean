module

public import Gacs.Paper.Uniform.LiveParityInputs
public import Gacs.Paper.Uniform.LiveTriples

/-! §§18–19.5. The literal parity writer obtains every command and decision on the first clean period from delivered old arguments. Code generation has a fixed clock and no additional input. -/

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

variable (V : Literal p m) (u : UpperRow s) (paint : Bool)
    (coins : ℕ → ℤ → Bool) (wide : Extra s)
    (ok : Height.Scale s.plan r) (codec : p.codec = Syntax.program)
    (md : p.mode = .guarded) (setup : p.setup = 305)
    (cap : Slot.boxes ≤ mailCount s) (fund : ∀ y : Wave.Triple s, Funded V (task y))
    (live : honest u paint)
include ok codec md setup cap fund live

theorem reads (root : Turn.seat s.next x = 0) :
    TwoReads V (seed u paint coins wide) root (Systematic.triple u x) := by
  have mail := cleared V u paint coins wide md (fund _)
  obtain ⟨clean,b⟩ := Systematic.valid u live root
  apply pinned ok codec (fund _) root md setup cap mail clean b (live.ink root)
  intro i
  have a : Wave.inside s.next i.val :=
    ⟨by omega,Int.ofNat_lt.mpr (i.isLt.trans (fund (Systematic.triple u x)).narrow)⟩
  have received := Systematic.travel mail x root _ a
  have here := received.1.trans (Systematic.located V u paint coins wide root a)
  have sides (j : Bool) :=
    (received.2 j).trans (Systematic.located V u paint coins wide (peer_root root j) a)
  rw [Int.toNat_natCast] at here
  refine ⟨fun _ => here,fun _ => sides false,fun _ => sides true,?_⟩
  exact fun j => sideReady mail root a le_rfl (Systematic.limit a) j

theorem colonies : Colonies V (seed u paint coins wide) :=
  fun x b => ⟨Systematic.triple u x,reads V u paint coins wide ok codec md setup cap fund live b⟩

theorem issued : Operates V u paint coins wide := by
  have a := colonies V u paint coins wide ok codec md setup cap fund live
  have f {x : ℤ} := reads (x:=x) V u paint coins wide ok codec md setup cap fund live
  exact ⟨a.strip,fun _ b _ e => a.decision (f b) e,fun _ b _ e _ l h => a.job (f b) e l h⟩


end Warp

end
end Gacs.Paper.Uniform.Live.Parity

