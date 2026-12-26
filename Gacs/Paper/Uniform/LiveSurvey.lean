module

public import Gacs.Paper.Uniform.LiveFunding
public import Gacs.Paper.Uniform.LiveHome
public import Gacs.Paper.Uniform.LiveWaveCover

/-! §18 → §19.5. A single spatial delivery property suffices for
every literal executed read of both reliable rounds. Nothing about
other addresses or their later post-office states is assumed. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve Template Access
open scoped Classical
noncomputable section

open Seventeen Desk Desk.Wave
open scoped Template.Eval

open Frontier
variable {s : Level} {p : Plan} {m : ℕ} {v : Literal p m} {d : Seed s}
    {x i : ℤ} {y : Wave.Triple s} {t : ℕ}


def Travel (v : Literal p m) (d : Seed s) :=
  ∀ x, Turn.seat s.next x = 0 → ∀ i, Wave.inside s.next i →
    let w := (d.memo v x (date s.next i s.next.compute) i).narrow
    w 2 = (d.memo v x 0 i).narrow 2 ∧
    ∀ j, w (2 * Slot.retrieved j) = (d.memo v (peer s.next x j) 0 i).narrow 2

variable {u : UpperRow s} {paint : Bool} {coins : ℕ → ℤ → Bool} {wide : Extra s}

theorem survey (codec : p.codec = wires) (mode : p.mode = .guarded)
    (fund : ∀ y : Wave.Triple s, Funded v (task y))
    (ok : honest u paint) (transport : Travel v (seed u paint coins wide))
    (root : Turn.seat s.next x = 0) :
    TwoReads v (seed u paint coins wide) root (triple u x) := by
  have mail := cleared v u paint coins wide mode (fund _)
  obtain ⟨clean,live⟩ := valid u ok root
  refine fromReceipt mail root (fund _) clean live (ok.ink root) (fun _ => rfl) ?_ codec
  intro j _
  have a : Wave.inside s.next j.val :=
    ⟨by omega,Int.ofNat_lt.mpr (j.isLt.trans (fund (triple u x)).narrow)⟩
  have h := transport x root _ a
  have here := (h.1.trans (located v u paint coins wide root a))
  have near (b : Bool) :=
    (h.2 b).trans (located v u paint coins wide (peer_root root b) a)
  rw [Int.toNat_natCast] at here
  exact ⟨here,near false,near true⟩

theorem connected (codec : p.codec = wires) (mode : p.mode = .guarded)
    (fund : ∀ y : Wave.Triple s, Funded v (task y))
    (ok : honest u paint) (transport : Travel v (seed u paint coins wide)) :
    Colonies v (seed u paint coins wide) :=
  fun x h => ⟨triple u x,survey codec mode fund ok transport h⟩


end
end Gacs.Paper.Uniform.Live.Systematic
