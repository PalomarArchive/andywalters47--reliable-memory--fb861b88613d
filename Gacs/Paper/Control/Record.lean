module

public import Gacs.Paper.S17.Colony
public import Gacs.Paper.Gap15.PriorGrant
public import Gacs.Paper.Gap15.ClearClock
public import Gacs.Paper.S17.Recoil
public import Gacs.Paper.S17.PurgeService
public import Gacs.Paper.Gap15.Progress

/-! The §§15–17 consumers in G need one local alphabet. It stores the control fields of §§12–14, the three activation delays, and the decision bits read by Finish. The program computing those decisions remains with §§19–20. -/

@[expose] public section

namespace Gacs.Paper.Control

open MeasureTheory Eleven Twelve Thirteen Fourteen
open Fifteen Seventeen
open Ten (Input)
open scoped ENNReal
section

variable {s : Level}

instance addressValid (x : Head s) : Decidable (Twelve.legal x) := by
  unfold Twelve.legal
  split <;> first | infer_instance | (simp only [innerAddr,usual,arm]; infer_instance)

abbrev goodCell (s : Level) := {x : Cell s // Twelve.legal x.toHead}

instance validCell : DecidablePred (fun x : Cell s => Twelve.legal x.toHead) :=
  fun x => addressValid x.toHead

def releaseDelay := healSpan * Gap15.growDelay

structure Decision where
  doomed : Bool
  growing : Bool → Bool
  color : Bool
  deriving Fintype

set_option synthInstance.maxSize 524288
set_option synthInstance.maxHeartbeats 1500000
set_option maxHeartbeats 2000000
noncomputable section
open scoped Classical
structure Watch where
  tick : Bool
  depth : Bool → Depth
  dying : Bool → Bool
  death : Timer p₁
  wish : Bool → Kind
  req : Bool → Request
  healing : Reach
  decaying : Bool
  deriving Fintype

structure Local extends Watch where
  markWait : Counter Gap15.markDelay
  release : Counter releaseDelay
  slowWait : Counter p₂
  passive : Counter p₁
  growWait : Bool → Bool → Counter Gap15.growDelay
  marchWait : Counter p₁
  thawWait : Counter coolTime
  syncWait : Counter 128
  raise : Bool
  dir : Bool
  doomDepth : Bool → Depth
  growDepth : Bool → Bool → Depth
  approval : Bool → Bool
  result : Decision
  deriving Fintype

set_option maxHeartbeats 600000 in
structure D (s : Level) extends Local where
  core : goodCell s
  ends : Ends s
  residence : Fin (100*s.U+1)
  deriving Fintype

end

abbrev S (s : Level) := Bool × D s

/-- Rates are properties of the robust medium. They are not inputs to the transition. -/
structure Rates (s : Level) where
  η : ℝ
  pos : 0 ≤ η
  noise : 0 ≤ Eleven.error s.plan.R η s.n ∧ Eleven.error s.plan.R η s.n ≤ 1
  bias : 0 ≤ Eleven.bias s.plan.R η s.n ∧ Eleven.bias s.plan.R η s.n ≤ 1/2

def zeroAge (s : Level) : Age s := ⟨0,by have := long_age s; omega⟩

def blankData (s : Level) : D s :=
  let a := zeroAge s
  let x : Cell s := {
    kind := .vac, addr := centerAddress s, age := a, color := false, doomed := false
    growing := fun _ => false, creating := fun _ => false, size := 0, dominant := false
    stageStart := a, stageEnd := stageUntil a 0, frozen := Fourteen.blank }
  { core := ⟨x,trivial⟩
    tick := false
    depth := fun _ => count 1
    dying := fun _ => false
    death := fresh p₁
    wish := fun _ => .latent
    req := fun _ => unloaded
    healing := 0
    decaying := false
    markWait := loaded _
    release := loaded _
    slowWait := loaded _
    passive := loaded _
    growWait := fun _ _ => loaded _
    marchWait := loaded _
    thawWait := loaded _
    syncWait := 0
    raise := false
    ends := fun _ => centerAddress s
    residence := 0
    dir := false
    doomDepth := fun _ => count 1
    growDepth := fun _ _ => count 1
    approval := fun _ => false
    result := ⟨false,fun _ => false,false⟩ }

def vac (s : Level) : S s := (false,blankData s)

def D.kind (d : D s) := d.core.val.kind

instance live (k : Kind) : Decidable k.live := by unfold Kind.live; infer_instance

/-- A late stock pays one call of service only after the active ages. -/
def D.late (d : D s) :=
  d.kind.live ∧ d.kind ≠ .member ∧ s.compute < d.core.val.age.val ∧
    Gap15.stopAt s < d.core.val.age.val ∧ s.U-1 ≤ d.core.val.age.val+12000*s.Q

scoped instance test_late (d : D s) : Decidable d.late := by
  unfold D.late
  infer_instance

def D.expired (d : D s) := d.late ∧ d.residence.val = 100*s.U

scoped instance test_expired (d : D s) : Decidable d.expired := by
  unfold D.expired
  infer_instance

def D.nextResidence (d : D s) : Fin (100*s.U+1) :=
  if d.late then ⟨min (100*s.U) (d.residence.val+1), Nat.lt_succ_of_le (min_le_left _ _)⟩ else 0

/-- Project a delayed Member bid only while the same letter can
actually grant it. The guard does not read the wish or any further site. -/
def D.liveBid (d : D s) (j : Bool) :=
  d.core.val.creating j = true ∧ d.kind = .member ∧ ¬legitimate d.core.val (!(!j)) ∧
  directionOK (!j) d.core.val ∧ (if d.kind.live then d.healing else 0).val < healSpan ∧
  d.decaying = false ∧ ¬(d.core.val.doomed = true ∧ s.U - 2*s.Q < d.core.val.age.val) ∧
  d.death.dying = false ∧ 1 < (d.depth (!j)).val ∧ d.dying (!j) = false

scoped instance test_liveBid (d : D s) (j : Bool) : Decidable (d.liveBid j) := by
  unfold D.liveBid legitimate expanding Kind.extension outward endCell directionOK towards
    germExpansion extension growth
  infer_instance

def D.actor (d : D s) : Actor s :=
  { d.core.val with
    depth := d.depth
    dying := ⟨d.death.dying,d.dying⟩
    wish := fun j => if d.wish j = .member ∧ ¬d.liveBid j then
      .latent else d.wish j
    createWait := fun _ => loaded _ }

def D.repair (d : D s) : Repair s :=
  { d.actor with
    healing := if d.kind.live then d.healing else 0
    decaying := d.decaying
    trail := d.doomDepth }

theorem D.liveBid_iff (d : D s) (j : Bool) :
    d.liveBid j ↔ d.core.val.creating j = true ∧ canGive d.repair (!j) := Iff.rfl

theorem D.member_iff (d : D s) (j : Bool) :
    d.repair.wish j = .member ↔ d.wish j = .member ∧ d.liveBid j := by
  change (if d.wish j = .member ∧ ¬d.liveBid j then .latent else d.wish j) = Kind.member ↔ _
  by_cases w : d.wish j = Kind.member <;> by_cases h : d.liveBid j <;> simp [w,h]

theorem D.other_bid (d : D s) (j : Bool) (k : Kind) (m : k ≠ .member) (l : k ≠ .latent) :
    d.repair.wish j = k ↔ d.wish j = k := by
  change (if d.wish j = .member ∧ ¬d.liveBid j then .latent else d.wish j) = k ↔ _
  split
  · rename_i h
    simp [h.1,Ne.symm m,Ne.symm l]
  rfl

/-- The Member bid includes its effective creation request on a present recipient. -/
theorem D.member_requested (d : D s) (j : Bool) (w : d.repair.wish j = .member) :
    d.repair.creating j = true :=
  ((d.member_iff j).mp w).2.1

theorem D.member_eligible (d : D s) (j : Bool) (w : d.repair.wish j = .member) :
    canGive d.repair (!j) :=
  ((d.member_iff j).mp w).2.2

def D.sprout (d : D s) : Sprout s := ⟨d.repair.toActor,d.ends,d.dir⟩
def D.station (d : D s) : Station := ⟨d.kind,d.death,d.passive⟩

def actor (v : S s) := v.2.repair.toActor

def raw (v : S s) : Actor s :=
  {v.2.actor with creating := fun j => (v.2.req j).on}

/-- Cells fit if they have one color. With the first argument, a latent cell fits everything. -/
def fits (free : Prop) (a b : S s) : Prop :=
  (free ∧ (a.2.kind = .latent ∨ b.2.kind = .latent)) ∨ a.2.core.val.color = b.2.core.val.color

theorem fits_ink {free : Prop} {a b : S s} (h : a.2.core.val.color = b.2.core.val.color) : fits free a b := .inr h

def alphabet (s : Level) : Ten.Alphabet (S s) (D s) where
  fits := fits (s.n = 0)
  vacancy := ⟨{v | v.2.kind = .vac}, vac s, rfl⟩
  bad := {v | v.2.kind = .vac ∧ v ≠ vac s}
  holes := fun _ h => h.1
  latent := {v | v.2.kind = .latent}
  sleeping := fun _ h q => Kind.noConfusion (h.symm.trans q)
  fields := Equiv.refl _

/-- The actor projection preserves the type-enforced address range. -/
theorem legal_actor (v : S s) : Twelve.legal (actor v).toHead := v.2.core.property

/-- The vacant symbol used to mask latent neighbours is clean. -/
theorem vac_clean (s : Level) : vac s ∉ (alphabet s).bad := fun g => g.2 rfl

/-- Every vacant argument on a clean read is the canonical symbol. -/
theorem clean_vac {v : S s} (a : v ∉ (alphabet s).bad) (k : v.2.kind = .vac) :
    v = vac s := by_contradiction (fun n => a ⟨k,n⟩)

def masked (i : Input (S s)) : Input (S s) :=
  ⟨i.center,fun j => if (i.side j).2.kind.live then i.side j else vac s,
    fun j => if i.center.2.kind ≠ .vac ∧ (i.side j).2.kind.live then i.adjacent j else false⟩

/-- The executable input mask is exactly the §10 port convention. -/
theorem masked_eq (i : Input (S s)) : masked i = ports (alphabet s) i := by
  unfold masked ports
  congr 1
  · funext j
    split
    · rename_i h; exact (ite_eq_left h).symm
    · rename_i h; exact (ite_eq_right h).symm
  · funext j
    split
    · rename_i h; exact (ite_eq_left h).symm
    · rename_i h; exact (ite_eq_right h).symm

end
end Gacs.Paper.Control
