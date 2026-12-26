module

public import Gacs.Paper.Uniform.LiveCleanScan

/-! §§19.3, 19.12. On the actual tiled line the clean
systematic reader sees the original letter at every colony.
This includes the old Rand trailer and every old mailbox. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.Clean
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Repair Recover ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N k : ℕ}


theorem join {w : ℕ} {s : Level} {p : Piece s → Strong.Word w}
    {m : Box s → Strong.Word w} {a : Packets s w}
    (hp : ∀ j, p j = a (payloadAt j)) (hm : ∀ j, m j = a (mailAt j)) :
    Fin.append p m = a := by
  funext k
  refine Fin.addCases (m := s.next.P) (n := mailCount s) (fun j => ?_) (fun j => ?_) k
  · exact (Fin.append_left p m j).trans (hp j)
  exact (Fin.append_right p m j).trans (hm j)

variable (u : UpperRow s) (paint : Bool) (coins : ℕ → ℤ → Bool) (spare : Extra s)
    (room : Slot.boxes ≤ mailCount s) (root : Turn.seat s.next x = 0)
include room root

set_option maxRecDepth 3000 in
theorem atZero (fund : ∀ y : Wave.Triple s, Funded v (task y)) :
    scan room ((seed u paint coins (placedData u spare)).line v 0) x =
      information (u x) := by
  rw [samples]
  refine Prod.ext ?_ (join ?_ ?_)
  · change (fun j : Draw.Strip s => ((seed u paint coins (placedData u spare)).memo v x 0 j.val).narrow 2) = Desk.narrow (u x)
    funext j
    have g := Systematic.located v u paint coins (placedData u spare) root
      (Proc.room (fund (triple u x)) j)
    rw [Int.toNat_natCast,Upper.readBit,dite_eq_left
      (show j.val < Binary.width s.next.next + (slots Access.fixed s.next).utility + 1 from j.isLt)] at g
    exact g
  · intro q
    exact everyPacket v u paint coins (mailData u spare) q root
  intro q
  refine Eq.trans ?_ (Fabric.assemble s.next (Recover.drawer u x q))
  unfold drawerNow
  apply congrArg (Fabric.gather s.next)
  funext j
  rw [Repair.observed _ _ _ _ _ room (show Slot.util < 30 by decide),arrayZero]
  exact Recover.sample u spare q j room root


end
end Gacs.Paper.Uniform.Live.Systematic.Clean
