module

public import Gacs.Paper.Uniform.LivePassRead
public import Gacs.Paper.Uniform.LivePeriod23

/-! §18 → §19.5. The old words no longer need an independent
adjacency or latch-stability hypothesis. Their real clocked sweeps
are the source of those bits throughout the evaluation. -/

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

private theorem adjacent (j : Bool) :
    line v d x i t (Ribbon.adj j) = ((d.memo v x t i).latch.port j).adj := by
  cases j <;> rfl

variable (same : p.codec = wires) (mail : EmptyMail v d)
    (root : Turn.seat s.next x = 0) (a : Wave.inside s.next i)
include mail root a

theorem sideReady (lo : date s.next i s.next.compute ≤ t)
    (hi : t ≤ 132*s.next.process) (j : Bool) :
    line v d x i t (Ribbon.adj j) = true := by
  rw [adjacent]
  obtain ⟨z,f⟩ := mail.cost
  exact Line23.marked_ (Line23.coldRun (v:=v) (d:=d) mail.cold) f mail.mode f.ample root a j
    (by rwa [Line23.day_zero,Nat.zero_add]) (by rwa [Line23.day_zero,Nat.zero_add])

omit mail root a in
theorem limit {s : Level} {i : ℤ} (b : Wave.inside s i) :
    date s i s.compute ≤ 132*s.process := by
  have w : s.Q ≤ s.compute := Fabric.available _
  have u := sides _ _ b
  have m : s.process = s.compute+s.compute := rfl
  unfold date
  omega

include same in
theorem flowing : Flow ⟨s.next,i,p.setup⟩ (line v d x i) := by
  obtain ⟨z,f⟩ := mail.cost
  refine ⟨fromMachine same f root a,a,f.ready,?_⟩
  intro t lo hi j
  exact (sideReady mail root a le_rfl (limit a) j).trans
    (sideReady mail root a lo hi.le j).symm

omit a in
theorem fromReceipt (fund : Funded v (task y)) (ok : Table.clean (task y))
    (live : Boot.live (task y)) (ink : Inked (task y) d.paint) (sides : ∀ j, y.adjacent j = true)
    (words : ∀ i : Fin (task y).q, i.val ≤ (task y).trailer →
      let read := start v d x i.val
      read 2 = Upper.readBit (Desk.narrow y.center) i.val ∧
      read 4 = Upper.readBit (Desk.narrow (y.side false)) i.val ∧
      read 6 = Upper.readBit (Desk.narrow (y.side true)) i.val)
    (codec : p.codec = wires) : TwoReads v d root y := by
  apply readTwice fund ok live ink
  intro i
  have inside : Wave.inside s.next i.val :=
    ⟨by omega,Int.ofNat_lt.mpr (i.isLt.trans fund.narrow)⟩
  refine ⟨flowing codec mail root inside,fun h => (words i h).1,fun h => (words i h).2.1,
    fun h => (words i h).2.2,?_⟩
  intro j
  exact (sideReady mail root inside le_rfl (limit inside) j).trans (sides j).symm

end
end Gacs.Paper.Uniform.Live.Systematic
