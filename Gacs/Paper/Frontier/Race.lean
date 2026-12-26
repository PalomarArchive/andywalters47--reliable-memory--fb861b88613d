module

public import Gacs.Paper.Frontier.Attack

/-! G → E. Translate partial §21.3 creation information into SelfOrg.replenish on the concrete projected history. -/

@[expose] public section

namespace Gacs.Paper.Frontier

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

open Fifteen
namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d)

/-- Universal input to §21.3. The last contact can be at
any position covering the old tile, not just at x. -/
structure Drop where
  x : ℤ
  a : Time
  v : Time
  t : Time
  order : a ≤ t
  recent : a < v+look p.base.plan j.n
  pos : 0 < v
  intact : safe j.w j.n x a t (9*B p.base.plan.R j.n)
  gap : trailing (shown p.orbit) j.w j.n x v t

variable {j}

structure Raid (f : Drop j) where
  loss : j.Loss f.x f.v
  r : Removal loss

theorem Drop.raid (f : Drop j) : Nonempty (Raid f) := by
  obtain ⟨b⟩ := j.loss f.pos f.gap
  have k : b.read := b.cover f.recent f.gap.1 f.intact
  obtain ⟨r⟩ := b.removal k
  exact ⟨⟨b,r⟩⟩

namespace Raid
variable {f : Drop j} (c : Raid f)

/-- First race in (21.4). At the forward port, either
the aligned slot fills, or a competing slot is occupied
and its outward creator was actually present. -/
def foremost :=
  ∃ u z, f.v ≤ u ∧ u ≤ f.v + look p.base.plan j.n ∧ j.present z u ∧
    (SelfOrg.offset c.r.aim f.x z = c.r.head + (j.M.B:ℤ) ∨
     (c.r.head + (j.M.B:ℤ) < SelfOrg.offset c.r.aim f.x z ∧
      SelfOrg.offset c.r.aim f.x z < c.r.head + 2*(j.M.B:ℤ) ∧
      Ten.creatorAt j.M.L j.M.Tr j.M.B j.h z j.M.P.lower u c.r.aim))

/-- Second creation is required only when aligned first
contact falls short of the tile. Keep the actual outstanding
timing question explicit at the §21.3 deadline. -/
def sequel :=
  ∀ u z, f.v ≤ u → u ≤ f.v + look p.base.plan j.n → j.present z u →
    SelfOrg.offset c.r.aim f.x z = c.r.head + (j.M.B:ℤ) →
    c.r.head + (j.M.B:ℤ) ≤ -(j.M.B:ℤ) →
    ∃ a y, u ≤ a ∧ a ≤ f.v + look p.base.plan j.n ∧ j.present y a ∧
      c.r.head + 2*(j.M.B:ℤ) ≤ SelfOrg.offset c.r.aim f.x y ∧
      SelfOrg.offset c.r.aim f.x y < c.r.head + 3*(j.M.B:ℤ)

/-- The physical creation outcomes imply the signed race,
including the creator at the same time in the displaced case. -/
theorem cross (i : c.foremost) (k : c.sequel) :
    race j.M.B c.r.head (visit (shown p.orbit) j.w j.n f.x c.r.aim f.v
      (f.v+look p.base.plan j.n)) := by
  obtain ⟨u,z,l,h,o,a|⟨a,b,e⟩⟩ := i
  · left
    refine ⟨⟨u,z,_,l,h,a,j.display.mpr ⟨o,rfl⟩⟩,?_⟩
    intro r
    obtain ⟨v,y,g,m,w,t,s⟩ := k u z l h o a r
    rcases t.eq_or_lt with t|t
    · exact .inl ⟨v,y,_,l.trans g,m,t.symm,j.display.mpr ⟨w,rfl⟩⟩
    exact .inr ⟨_,t,s,v,y,_,l.trans g,m,rfl,j.display.mpr ⟨w,rfl⟩⟩
  exact .inr ⟨_,a,b,⟨u,z,_,l,h,rfl,j.display.mpr ⟨o,rfl⟩⟩,c.r.creator l h e⟩

end Raid

/-- A real trailing loss, together with only the outstanding
survival and forward-creation facts, satisfies the
exact replenish predicate consumed by the amplifier. -/
theorem supply
    (keep : ∀ (f : Drop j) (c : Raid f), c.r.survives f.t)
    (first : ∀ (f : Drop j) (c : Raid f), f.v+look p.base.plan j.n ≤ f.t → c.foremost)
    (second : ∀ (f : Drop j) (c : Raid f), f.v+look p.base.plan j.n ≤ f.t → c.sequel) :
    replenish (shown p.orbit) j.w j.n := by
  intro x a t v l k pos h g
  let f : Drop j := ⟨x,a,v,t,l,k,pos,h,g⟩
  obtain ⟨c⟩ := f.raid
  refine ⟨c.r.aim,c.r.head,c.r.reach.1,c.r.outside g (keep f c),?_,?_⟩
  · intro u y e w
    exact ⟨c.r.source,_,rfl,j.display.mpr ⟨keep f c u y e w,rfl⟩⟩
  intro h
  exact c.cross (first f c h) (second f c h)

end Stage

end
end Gacs.Paper.Frontier
