module

public import Gacs.Paper.Uniform.LiveRibbonTime
public import Gacs.Paper.Uniform.LiveFirstWide

/-! §§19.7–11. Clean systematic payload on the tiled line. At
one simultaneous cut, after repair and before the explicit
fromMail operation, all complete upper packets still equal the
old inputs. The later 19.11 order can deliberately change one.
This statement is about information bits, not redundancy. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve Template Access Seventeen Desk Desk.Wave Frontier Twenty
open Desk.Wave.LocalCopy
open scoped Classical Template.Eval
noncomputable section
variable {s : Level} {p : Plan} {m : ℕ} (v : Literal p m)
    (u : UpperRow s) (paint : Bool) (coins : ℕ → ℤ → Bool) (spare : Extra s)
    {x : ℤ}

theorem completePayload (codec : p.codec = wires) (mode : p.mode = .guarded)
    (fund : ∀ y : Wave.Triple s, Funded v (task y)) (ok : honest u paint)
    (room : Slot.boxes ≤ mailCount s) (root : Turn.seat s.next x = 0)
    (q : Piece s.next) :
    Repair.physical v (seed u paint coins (loaded u spare)) x (Repair.stop s p) q =
      fieldAt u x q := by
  have g := allRead v u paint coins (loaded u spare) codec mode fund ok
  have h : Colonies v (seed u paint coins (loaded u spare)) := fun k e => ⟨triple u k,g k e⟩
  exact (Repair.physicalEnd h (g x root) mode (.inl codec) room q).trans
    (everyPacket v u paint coins spare q root)

theorem firstRepair (setup : ℕ) (c : ℝ) (hc : 1 < c)
    (K : ℕ) (positive : 2^19 ≤ K) (cutoff : ℕ) :
    ∃ g : Eleven.Layout, Lift21.Margins c g ∧ g.K = K ∧ g.h = 129 ∧ cutoff ≤ g.R ∧
      ∀ n (u : UpperRow ⟨g,n⟩), ∀ paint, honest u paint → ∀ coins spare,
        ∀ x, Turn.seat (Level.next ⟨g,n⟩) x = 0 → ∀ q,
          Repair.physical (literal setup 128) (seed u paint coins (loaded u spare))
            x (Repair.stop ⟨g,n⟩ (plan setup)) q = fieldAt u x q := by
  obtain ⟨g,a,b,h,l,w⟩ := sized setup c hc K positive cutoff
  refine ⟨g,a,b,h,l,?_⟩
  intro n u paint ok coins spare x root q
  exact completePayload _ _ _ _ _ rfl rfl (w n) ok
    (Store.slots ⟨g,n⟩ (show 129 ≤ g.h from h.ge)) root q

end
end Gacs.Paper.Uniform.Live.Systematic
