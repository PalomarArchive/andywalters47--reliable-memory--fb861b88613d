module

public import Gacs.Paper.Frontier.HueArmRoot

/-! §§14.13–15. An arm cell of either kind has an earlier member of its own color and home. -/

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

/-- A new arm cell of either kind copies the color and the next address of an arm or member behind it. -/
theorem armBehind (act : Follows w z) (prior : w.center.2.kind = .latent)
    (new : z.kind = .growth D ∨ z.kind = .channel D) :
    let y := (w.side (!D)).2
    w.adjacent (!D) ∧ y.kind.live ∧ y.kind ≠ .germ ∧
    y.repair.addr.val = z.repair.addr.val+sign (!D) ∧ z.core.val.color = y.core.val.color := by
  have live : z.kind.live := by rcases new with h|h <;> simp [h,Kind.live]
  have ng : z.kind ≠ .germ := by rcases new with h|h <;> simp [h]
  obtain ⟨b,c,k,rule,_,read,pos,ok,eq⟩ := act.nongerm prior live ng
  have zz : z.kind = c := congrArg (fun y : Cell s => y.kind) eq
  subst c
  obtain ⟨m,tag,_⟩ := rule.2.2.resolve_left (fun h => by rcases new with e|e <;> simp [e] at h)
  have same : b = !D := by
    rcases new with e|e <;> rw [e] at tag <;> cases m <;> simp [Fourteen.ext] at tag <;>
      rw [tag,Bool.not_not]
  subst b
  have saved := congrArg (fun v : Cell s => v.color) eq
  have addr : z.repair.addr = k := congrArg (fun v : Cell s => v.addr) eq
  refine ⟨((animate_iff _ _).mp read).2.2,ok.2.1,fun h => ng (ok.2.2.1.mpr h),?_,saved⟩
  rw [addr]
  exact pos

/-- A member of color d at the entry port of the body of o. -/
def Sent (j : MachineStage g) (o : ℤ) (D d : Bool) (t : Time) :=
  ∃ u < t, let y := col j (axis j o) (port j D) u
    y.kind = .member ∧ y.repair.addr.val = port j D+sign D*j.s.Q ∧ y.core.val.color = d

def Homed (j : MachineStage g) (o : ℤ) (v : Time) :=
  ∀ i : Address j.s, innerAddr j.s i.val → ∀ D : Bool,
    let z := col j (axis j o) i.val v
    z.repair.addr.val = i.val+sign D*j.s.Q → z.kind = .growth D ∨ z.kind = .channel D →
      Sent j o D z.core.val.color v

private theorem Sent.later (h : Sent j o D d q) (le : q ≤ t) : Sent j o D d t := by
  obtain ⟨u,lt,rest⟩ := h
  exact ⟨u,lt.trans_le le,rest⟩

private theorem send (qt : q < t) (prior : Homed (g:=g) j o q) (inside : innerAddr j.s i.val)
    (raw : (col j (axis j o) i.val t).repair.addr.val = i.val+sign D*j.s.Q)
    (act : Follows (atCol j (axis j o) i.val q) (col j (axis j o) i.val t))
    (sleep : (col j (axis j o) i.val q).kind = .latent)
    (kind : (col j (axis j o) i.val t).kind = .growth D ∨ (col j (axis j o) i.val t).kind = .channel D) :
    Sent j o D (col j (axis j o) i.val t).core.val.color t := by
  obtain ⟨see,live,ng,place,copy⟩ := armBehind act sleep kind
  obtain ⟨_,same⟩ := Stage.nearby (j:=j) (x:=Pressure.body j (axis j o) i.val)
    (t:=q) (i:=!D) see
  let x := i.val+sign (!D)
  let z := col j (axis j o) x q
  change ((atCol j (axis j o) i.val q).side (!D)).2 =
    j.data (donor j (Pressure.body j (axis j o) i.val) (!D)) q at same
  rw [donorBody] at same
  change _ = z at same
  rw [same] at live ng place copy
  rw [copy]
  let b : Address j.s := ⟨x,by
    rw [Set.mem_Ico]
    cases D <;> simp [x,sign,innerAddr] at inside ⊢ <;> omega⟩
  have pos : z.repair.addr.val = x + sign D*j.s.Q := by rw [place,raw];unfold x;ring
  by_cases here : innerAddr j.s x
  · exact (prior b here D pos (wingFee (s:=j.s) here pos live ng)).later qt.le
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
  exact ⟨mem,pos,rfl⟩

/-- Trace an arm cell of either kind over the body of o back to a member of its own color and home. -/
theorem armHome (start : j.startBirth) (dry : Dry (g:=g) j o t) {k : ℕ} (ok : k < j.s.Q)
    (raw : (j.data (pitch j o k) t).repair.addr.val = (k:ℤ)+sign D*j.s.Q)
    (kind : (j.data (pitch j o k) t).kind = .growth D ∨ (j.data (pitch j o k) t).kind = .channel D) :
    Sent j o D (j.data (pitch j o k) t).core.val.color t := by
  suffices ∀ m : ℕ, ∀ v : Time, ⌊v⌋₊ = m → v ≤ t → Homed (g:=g) j o v by
    let i : Address j.s := ⟨(k:ℤ),by rw [Set.mem_Ico];omega⟩
    have p := this _ t rfl le_rfl i ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr ok⟩ D
    dsimp only [i,col] at p
    rw [atPitch] at p
    exact p raw kind
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro v date paid i inside D z raw kind
    have live : z.kind.live := by rcases kind with h|h <;> simp [h,Kind.live]
    obtain ⟨q,_,older,lag,_,_,_,on,act⟩ := priorPaid start dry paid (i:=i)
      ⟨(by exact (by decide : (-1:ℤ) ≤ 0).trans inside.1),inside.2.le⟩ live
    have early : q ≤ t := (le_self_add.trans lag).trans paid
    have strict : q < v := by
      by_contra! h
      exact older.not_ge (Nat.floor_mono h)
    have prev := ih _ (older.trans_eq date) q rfl early
    let y := col j (axis j o) i.val q
    by_cases sleep : y.kind = .latent
    · exact send strict prev inside raw act sleep kind
    have was : y.kind.live := ⟨((Assembly.receiver.design g).present _ _).mp on,sleep⟩
    obtain ⟨eq,loc,_⟩ := arm_forward act was live
      (show z.kind ≠ .member by rcases kind with h|h <;> simp [h])
    have hue : z.core.val.color = y.core.val.color := act.live_hue was live.1
    rw [hue]
    exact (prev i inside D ((congrArg Subtype.val loc).trans raw)
      (kind.imp eq.trans eq.trans)).later strict.le

#print axioms armHome

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.FirstInk
