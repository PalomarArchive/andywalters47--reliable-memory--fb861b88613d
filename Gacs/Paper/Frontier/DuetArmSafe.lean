module

public import Gacs.Paper.Time19.PressureRipeRangeGerm
public import Gacs.Paper.Time19.PressureInbound
public import Gacs.Paper.Time19.PressureRipeRangePrice
public import Gacs.Paper.Frontier.DuetArmDonor
public import Gacs.Paper.Frontier.DuetArmSide
public import Gacs.Paper.Frontier.DuetSafeIssuer
public import Gacs.Paper.Frontier.DuetArmSafeGoal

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


theorem safeIssuer : SafeIssuer := by
  intro g j o t start dry i lo hi D z member flag ad
  have live : (col j (axis j o) i.val t).kind.live := by change z.kind.live;simp [member,Kind.live]
  obtain ⟨_,_,_,_,_,_,_,_,act⟩ := priorPaid start dry le_rfl (i:=i) ⟨lo,hi⟩ live
  exact issuerSafe act member flag ad

def Safe (j : MachineStage g) (o : ℤ) (v : Time) :=
  ∀ i : Address j.s, innerAddr j.s i.val → ∀ D : Bool,
    let z := col j (axis j o) i.val v
    z.repair.addr.val = i.val+sign D*j.s.Q → z.kind = .growth D → z.core.val.doomed = false

private theorem donate (start : j.startBirth) (dry : Dry (g:=g) j o q)
    (prior : Safe (g:=g) j o q) (inside : innerAddr j.s i.val)
    (raw : (col j (axis j o) i.val t).repair.addr.val = i.val+sign D*j.s.Q)
    (act : Follows (atCol j (axis j o) i.val q) (col j (axis j o) i.val t))
    (sleep : (col j (axis j o) i.val q).kind = .latent)
    (kind : (col j (axis j o) i.val t).kind = .growth D) :
    (col j (axis j o) i.val t).core.val.doomed = false := by
  obtain ⟨see,live,ng,place,ad,flag,late,copy⟩ := armDonor act sleep kind
  obtain ⟨_,same⟩ := Stage.nearby (j:=j) (x:=Pressure.body j (axis j o) i.val)
    (t:=q) (i:=!D) see
  let x := i.val+sign (!D)
  let z := col j (axis j o) x q
  change ((atCol j (axis j o) i.val q).side (!D)).2 =
    j.data (donor j (Pressure.body j (axis j o) i.val) (!D)) q at same
  rw [donorBody] at same
  change _ = z at same
  rw [same] at live ng place ad flag late copy
  rw [copy]
  have bound : -1 ≤ x ∧ x ≤ j.s.Q := by
    cases D <;> simp [x,sign,innerAddr] at inside ⊢ <;> omega
  let b : Address j.s := ⟨x,by rw [Set.mem_Ico];unfold innerAddr at inside;omega⟩
  have pos : z.repair.addr.val = x + sign D*j.s.Q := by rw [place,raw];unfold x;ring
  by_cases here : innerAddr j.s x
  · rcases wingFee (s:=j.s) here pos live ng with birth|ch
    · exact prior b here D pos birth
    have fee := (armCharge start dry b here D pos).2 ch
    change z.repair.age.val + _ ≤ j.s.compute + 300*leftward j.s D x at fee
    have wall := (channelSpace (s:=j.s) ch pos here).2.1
    change growAt j.s < z.repair.age.val at late
    have room := chargeRoom (Sprout.funds j)
    omega
  have inner : innerAddr j.s z.repair.addr.val := by
    cases D <;> simp [innerAddr,x,sign] at pos here inside ⊢ <;> omega
  have law : @Twelve.legal j.s z.repair.toCell.toHead := z.core.property
  have mem : z.kind = .member := by
    change innerAddr j.s z.repair.toCell.addr.val at inner
    change z.repair.toCell.kind.live at live
    change z.repair.toCell.kind ≠ .germ at ng
    change z.repair.toCell.kind = .member
    unfold Twelve.legal at law
    cases tag : z.repair.toCell.kind <;>
      simp [Kind.live,tag,Twelve.arm,innerAddr] at law live ng inner ⊢ <;>
      split_ifs at law <;> omega
  exact safeIssuer start dry b bound.1 bound.2 D mem flag ad

theorem armSafe : ArmSafe := by
  intro g j o t start dry
  suffices ∀ m : ℕ, ∀ v : Time, ⌊v⌋₊ = m → v ≤ t → Safe (g:=g) j o v by
    intro k ok D
    let i : Address j.s := ⟨(k:ℤ),by rw [Set.mem_Ico];omega⟩
    have p := this _ t rfl le_rfl i ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr ok⟩ D
    dsimp only [i,col] at p
    rw [atPitch] at p
    exact p
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro v date paid i inside D z raw kind
    have live : z.kind.live := by simp [kind,Kind.live]
    obtain ⟨q,_,older,lag,_,_,_,on,act⟩ := priorPaid start dry paid (i:=i)
      ⟨(by exact (by decide : (-1:ℤ) ≤ 0).trans inside.1),inside.2.le⟩ live
    have early : q ≤ t := (le_self_add.trans lag).trans paid
    have prev := ih _ (older.trans_eq date) q rfl early
    let y := col j (axis j o) i.val q
    by_cases sleep : y.kind = .latent
    · exact donate start (fun u h => dry u (h.trans early)) prev inside raw act sleep kind
    have was : y.kind.live := ⟨((Assembly.receiver.design g).present _ _).mp on,sleep⟩
    obtain ⟨eq,loc,_⟩ := arm_forward act was live (show z.kind ≠ .member by simp [kind])
    exact (growthInherits act was kind).trans
      (prev i inside D ((congrArg Subtype.val loc).trans raw) (eq.trans kind))

#print axioms armSafe

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.FirstInk

