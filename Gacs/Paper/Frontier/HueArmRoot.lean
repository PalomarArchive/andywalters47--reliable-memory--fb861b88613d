module

public import Gacs.Paper.Frontier.DuetArmSafe
public import Gacs.Paper.Frontier.HueArm

/-! §§14.13–15, 21.12. Every growth arm over a clean body was issued by an earlier member of its own color, at the end
place of the neighboring body, of an age beyond `growAt`. The proof is the one of `armSafe`, with the color and
the issuer carried in place of the retirement bit. -/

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
variable {D d : Bool} {s : Level} {i : Address j.s}
variable {w : Input (Control.S s)} {z : Control.D s}

/-- A new growth cell copies the color of the cell behind it. -/
theorem donorHue (act : Follows w z) (prior : w.center.2.kind = .latent)
    (new : z.kind = .growth D) :
    z.core.val.color = (w.side (!D)).2.core.val.color := by
  have live : z.kind.live := by simp [new,Kind.live]
  have ng : z.kind ≠ .germ := by simp [new]
  obtain ⟨b,c,k,rule,_,read,pos,ok,eq⟩ := act.nongerm prior live ng
  have zz : z.kind = c := congrArg (fun y : Cell s => y.kind) eq
  subst c
  obtain ⟨m,tag,take⟩ := rule.2.2.resolve_left (fun h => by simp [new] at h)
  rw [new] at tag
  cases m
  · simp [Fourteen.ext] at tag
  have same : b = !D := by
    have r : D = !b := Kind.growth.inj tag
    rw [r,Bool.not_not]
  subst b
  have saved := congrArg (fun v : Cell s => v.color) eq
  exact saved

/-- The end place next to the body of o, from which an arm of direction D enters it. -/
def port (j : MachineStage g) (D : Bool) : ℤ := if D then -1 else j.s.Q

/-- A member of color d at the entry port, old enough to send a growth arm. -/
def Issued (j : MachineStage g) (o : ℤ) (D d : Bool) (t : Time) :=
  ∃ u < t, let y := col j (axis j o) (port j D) u
    y.kind = .member ∧ y.repair.addr.val = port j D+sign D*j.s.Q ∧ y.core.val.color = d ∧
      growAt j.s < y.repair.age.val

def Rooted (j : MachineStage g) (o : ℤ) (v : Time) :=
  ∀ i : Address j.s, innerAddr j.s i.val → ∀ D : Bool,
    let z := col j (axis j o) i.val v
    z.repair.addr.val = i.val+sign D*j.s.Q → z.kind = .growth D → Issued j o D z.core.val.color v

private theorem Issued.later (h : Issued j o D d q) (le : q ≤ t) : Issued j o D d t := by
  obtain ⟨u,lt,rest⟩ := h
  exact ⟨u,lt.trans_le le,rest⟩

private theorem root (start : j.startBirth) (dry : Dry (g:=g) j o q) (qt : q < t)
    (prior : Rooted (g:=g) j o q) (inside : innerAddr j.s i.val)
    (raw : (col j (axis j o) i.val t).repair.addr.val = i.val+sign D*j.s.Q)
    (act : Follows (atCol j (axis j o) i.val q) (col j (axis j o) i.val t))
    (sleep : (col j (axis j o) i.val q).kind = .latent)
    (kind : (col j (axis j o) i.val t).kind = .growth D) :
    Issued j o D (col j (axis j o) i.val t).core.val.color t := by
  obtain ⟨see,live,ng,place,ad,flag,late,_⟩ := armDonor act sleep kind
  have copy := donorHue act sleep kind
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
    · exact (prior b here D pos birth).later qt.le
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
  have gate : x = port j D := by
    cases D <;> simp [port,x,sign,innerAddr] at here inside ⊢ <;> omega
  refine ⟨q,qt,?_⟩
  rw [←gate]
  exact ⟨mem,pos,rfl,late⟩

/-- Trace a growth cell of any color over the body of o back to its issuer. -/
theorem armIssuer (start : j.startBirth) (dry : Dry (g:=g) j o t) {k : ℕ} (ok : k < j.s.Q)
    (raw : (j.data (pitch j o k) t).repair.addr.val = (k:ℤ)+sign D*j.s.Q)
    (kind : (j.data (pitch j o k) t).kind = .growth D) :
    Issued j o D (j.data (pitch j o k) t).core.val.color t := by
  suffices ∀ m : ℕ, ∀ v : Time, ⌊v⌋₊ = m → v ≤ t → Rooted (g:=g) j o v by
    let i : Address j.s := ⟨(k:ℤ),by rw [Set.mem_Ico];omega⟩
    have p := this _ t rfl le_rfl i ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr ok⟩ D
    dsimp only [i,col] at p
    rw [atPitch] at p
    exact p raw kind
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro v date paid i inside D z raw kind
    have live : z.kind.live := by simp [kind,Kind.live]
    obtain ⟨q,_,older,lag,_,_,_,on,act⟩ := priorPaid start dry paid (i:=i)
      ⟨(by exact (by decide : (-1:ℤ) ≤ 0).trans inside.1),inside.2.le⟩ live
    have early : q ≤ t := (le_self_add.trans lag).trans paid
    have strict : q < v := by
      by_contra! h
      exact older.not_ge (Nat.floor_mono h)
    have prev := ih _ (older.trans_eq date) q rfl early
    let y := col j (axis j o) i.val q
    by_cases sleep : y.kind = .latent
    · exact root start (fun u h => dry u (h.trans early)) strict prev inside raw act sleep kind
    have was : y.kind.live := ⟨((Assembly.receiver.design g).present _ _).mp on,sleep⟩
    obtain ⟨eq,loc,_⟩ := arm_forward act was live (show z.kind ≠ .member by simp [kind])
    have hue : z.core.val.color = y.core.val.color := act.live_hue was live.1
    rw [hue]
    exact (prev i inside D ((congrArg Subtype.val loc).trans raw) (eq.trans kind)).later strict.le

#print axioms armIssuer

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.FirstInk
