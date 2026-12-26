module

public import Gacs.Paper.Uniform.LiveEntryPlace

/-! §§18.1–4,19.5–11. At the beginning of the three passes,
every systematic argument drawer is the specified old upper word.
This uses exact transport, pre-Process calls and full repair. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.Recover
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Repair
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z : ℕ}


def rootAt (s : Level) (x : ℤ) (side : Option Bool) :=
  match side with
  | none => x
  | some j => peer s x j

def inputAt (side : Option Bool) :=
  match side with
  | none => Slot.util
  | some j => Slot.retrieved j

theorem inputLimits (side : Option Bool) : 1 ≤ inputAt side ∧ inputAt side ≤ 3 := by
  rcases side with _|(_|_) <;> decide

theorem atRoot (root : Turn.seat s.next x = 0) (side : Option Bool) :
    Turn.seat s.next (rootAt s.next x side) = 0 := by
  cases side with
  | none => exact root
  | some k => exact peer_root root k

variable {root : Turn.seat s.next x = 0} {y : Wave.Triple s}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (cd : Writing p s)
    (room : Slot.boxes ≤ mailCount s)
    (r : Wave.inside s.next i)
    (lo : s.next.compute ≤ Wave.count s.next i t)
    (hi : t < date s.next i s.next.process)


include room r root in
theorem across (em : EmptyMail v d) (side : Option Bool) :
    atAge v d x i s.next.compute (inputAt side) =
      d.array v (rootAt s.next x side + i) 0 (mailAt (lower room (b:=Slot.util) (by decide))) := by
  have hb : inputAt side < 30 := by have := inputLimits side;omega
  rw [atAge,Repair.observed _ _ _ _ _ room hb]
  cases side with
  | none => exact em.source room root r false false false le_rfl
  | some k => exact em.packet room root r k false false

variable (u : UpperRow s) (paint : Bool) (coins : ℕ → ℤ → Bool) (spare : Extra s)
    (fund : ∀ y : Wave.Triple s, Funded v (task y)) (ok : honest u paint)

include md cd room fund ok in
theorem readBy (wide : Extra s) :
    ∀ k (root : Turn.seat s.next k = 0),
      TwoReads v (seed u paint coins wide) root (triple u k) := by
  rcases cd with e|⟨f,a,r₀,scale⟩
  · exact allRead v u paint coins wide e md fund ok
  exact fun _ h => Parity.Warp.reads v u paint coins wide scale f md a room fund ok h

include md cd room root fund ok in
theorem allDrawers (side : Option Bool) (q : Box s.next) :
    tray v (seed u paint coins (placedData u spare)) x (done s p)
      (inputAt side) (baseAt q) = drawer u (rootAt s.next x side) q := by
  let d := seed u paint coins (placedData u spare)
  have g := readBy md cd room u paint coins fund ok (placedData u spare)
  have h : Colonies v d := fun k e => ⟨triple u k,g k e⟩
  have em : EmptyMail v d := cleared v u paint coins _ md (fund _)
  have b := inputLimits side
  refine ((repairComplete h (g x root) md cd room).lanes (inputAt side)
    (by omega) (by unfold safeLane;omega) _ (space q)).trans ?_
  refine Eq.trans ?_ (Fabric.assemble s.next (drawer u (rootAt s.next x side) q))
  apply congrArg (Fabric.gather s.next)
  funext j
  have col := subcolumn (space q) j
  have w := oldAt h (g x root) md cd room col b.1 b.2
  refine w.trans ((across (root:=root) room col em side).trans ?_)
  unfold d
  rw [arrayZero]
  exact sample u spare q j room (atRoot root side)


end
end Gacs.Paper.Uniform.Live.Systematic.Recover
