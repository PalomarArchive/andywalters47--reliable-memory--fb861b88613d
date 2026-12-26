module

public import Gacs.Paper.Time19.PressureRipeRangeGerm
public import Gacs.Paper.Time19.PressureInbound
public import Gacs.Paper.Time19.PressureRipeRangePrice
public import Gacs.Paper.Frontier.DuetArmCost

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.FirstInk
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
open Control
open Ten (Input)
set_option maxRecDepth 4096
set_option maxHeartbeats 750000
noncomputable section

open Time19.Chase Time19.Chase.Pressure Time19.Chase.Pressure.Ripe
open Seventeen.Locus Gap15 Cradle Cradle.Glass Ribbon
variable {g : Goal} {j : MachineStage g} {o c x : ℤ} {v t q r : Time}

open Stage Cradle.Splice Ridge
variable {D : Bool} {s : Level} {i : Address j.s}


variable {l : ℤ} {z : Control.D s}

theorem channelSpace (k : z.kind = .channel D)
    (raw : z.repair.addr.val = l+sign D*s.Q) (inside : innerAddr s l) :
    1 ≤ leftward s D l ∧ leftward s D l ≤ s.Q ∧ innerAddr s (l+sign D) ∧
    leftward s D (l+sign D)+1 = leftward s D l := by
  have law : Twelve.legal z.repair.toCell.toHead := z.core.property
  have eq : z.repair.toCell.kind = .channel D := k
  simp only [Twelve.legal,eq] at law
  have bound := law.2.2
  change -(s.Q:ℤ)+1 ≤ z.repair.addr.val ∧ z.repair.addr.val ≤ 2*s.Q-2 at bound
  cases D <;> simp [innerAddr,leftward,sign] at inside raw ⊢ <;> omega

theorem wingFee (inside : innerAddr s l) (raw : z.repair.addr.val = l+sign D*s.Q)
    (live : z.kind.live) (ng : z.kind ≠ .germ) :
    z.kind = .growth D ∨ z.kind = .channel D := by
  have law : Twelve.legal z.repair.toCell.toHead := z.core.property
  have off : z.kind ≠ .member := by
    intro bad
    have eq : z.repair.toCell.kind = .member := bad
    simp only [Twelve.legal,eq] at law
    change innerAddr s z.repair.addr.val at law
    cases D <;> simp [innerAddr,sign] at raw inside law <;> omega
  have on : l.toNat < s.Q := by unfold innerAddr at inside;omega
  exact (wingKind (D:=D) (X:=z.repair.toCell) on law live off ng
    (show z.repair.addr.val = (l.toNat:ℤ)+sign D*s.Q by
      rw [Int.toNat_of_nonneg inside.1,raw])).1

/-- A physically present link spends one pitch of the tariff. -/
theorem billAlong (tax : Toll (g:=g) j o t)
    (inside : innerAddr j.s i.val)
    (raw : (col j (axis j o) i.val t).repair.addr.val = i.val+sign D*j.s.Q)
    (kind : (col j (axis j o) i.val t).kind = .channel D)
    (young : (col j (axis j o) i.val t).repair.age.val + 1 < growAt j.s)
    (link : let u := cells (atCol j (axis j o) i.val t)
            u.adjacent D ∧ (u.side D).kind.live ∧ Thirteen.sameWork u.center (u.side D) D) :
    (col j (axis j o) i.val t).repair.age.val + 266 ≤
      j.s.compute + 300*leftward j.s D i.val := by
  let w := atCol j (axis j o) i.val t
  let z := (w.side D).2
  let y := col j (axis j o) i.val t
  obtain ⟨_,_,next,dist⟩ := channelSpace (s:=j.s) kind raw inside
  have eq : z = col j (axis j o) (i.val+sign D) t := by
    obtain ⟨_,same⟩ := Stage.nearby (j:=j) (x:=Pressure.body j (axis j o) i.val) (t:=t) (i:=D) link.1
    change z = j.data (donor j (Pressure.body j (axis j o) i.val) D) t at same
    rw [donorBody] at same
    exact same
  have address : z.repair.addr.val = (i.val+sign D)+sign D*j.s.Q := by
    have prior : z.repair.addr.val = y.repair.addr.val+sign D := link.2.2.2.1
    change y.repair.addr.val = _ at raw
    rw [prior,raw]
    ring
  have nongerm : z.kind ≠ .germ := by
    intro k
    have wrong : y.kind = .germ := link.2.2.2.2.1.mpr k
    exact Kind.noConfusion (kind.symm.trans wrong)
  have legs : y.repair.age.val ≤ z.repair.age.val + 1 ∧
      z.repair.age.val ≤ y.repair.age.val + 1 := by
    rcases link.2.2.1 with ⟨_,a,b⟩|⟨_,a,b⟩
    · exact ⟨b,Nat.le_succ_of_le a⟩
    exact ⟨Nat.le_succ_of_le a,b⟩
  let r : Address j.s := ⟨i.val+sign D,by rw [Set.mem_Ico];change 0 ≤ i.val+sign D ∧ i.val+sign D < (j.s.Q:ℤ) at next;omega⟩
  have paid : TariffAt j.s D (i.val+sign D) z := by
    rw [eq] at address ⊢
    exact tax r next D address
  change y.repair.age.val + 1 < _ at young
  change y.repair.age.val + 266 ≤ _
  rcases wingFee next address link.2.1 nongerm with k|k
  · have := paid.1 k
    omega
  have := paid.2 k
  omega

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.FirstInk

