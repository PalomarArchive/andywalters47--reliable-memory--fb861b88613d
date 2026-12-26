module

public import Race.EndRecord
public import Gacs.Paper.Time19.PressureMature

/-! §§14.12, 14.16. How old a cell must be. A bid is posted only when three twentieths of the growing time of its
stage have passed, and only for cells inside the counted size. So a cell at distance d from its center was made
by a bidder of age at least 3R d/20, and ages of germs do not fall. A cell far from the center is therefore old. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)
variable {g : Goal} {e : Round g} {y : ℤ} {r : Bool} {q t : Time}

/-- A posted germ order comes from a cell strictly inside the counted size, three twentieths into the growing time. -/
theorem wishDue (seed : Seeded) (guard : coreGuard (installed g).plan e.j.n e.x y)
    (time : q ≤ e.stop) (live : (e.j.data y q).kind = .germ)
    (wish : (e.j.data y q).sprout.wish r = .germ) :
    let d := (e.j.data y q).sprout
    3*(e.j.s.plan.R*((centerDist d.toCell).toNat+1)) ≤ 20*d.age.val ∧
      ((centerDist d.toCell).toNat = 0 ∨ r = decide (center e.j.s < d.addr.val)) := by
  obtain ⟨u,_,early,_,step⟩ := priorHere (seed g e.j) guard time (by rw [live];decide)
  obtain ⟨old,growth,_,_,_,_,_,way,small,_,due⟩ := step.germWants live r wish
  obtain ⟨addr,_,_⟩ := captured step old live
  have older : (e.j.data y u).core.val.age.val ≤ (e.j.data y q).core.val.age.val := by
    rw [(readout step old live).2.1]; exact advances (i:=sight e.j y u) old
  have same : centerDist (e.j.data y q).sprout.toCell = centerDist (e.j.data y u).sprout.toCell := by
    exact congrArg (fun a : Address e.j.s => |a.val - center e.j.s|) addr
  have b := dist_toNat (e.j.data y u).sprout.toCell
  change _ = |(e.j.data y u).core.val.addr.val - center e.j.s| at b
  change |(e.j.data y u).core.val.addr.val - center e.j.s| < ((e.j.data y u).core.val.size.val:ℤ) at small
  change 20*(e.j.data y u).core.val.stageStart.val + 3*(e.j.s.plan.R*(e.j.data y u).core.val.size.val) ≤
    20*(e.j.data y u).core.val.age.val at due
  dsimp only
  rw [same]
  refine ⟨?_,?_⟩
  · have inside : (centerDist (e.j.data y u).sprout.toCell).toNat + 1 ≤ (e.j.data y u).core.val.size.val := by omega
    have := Nat.mul_le_mul_left e.j.s.plan.R inside
    change _ ≤ 20*(e.j.data y q).core.val.age.val
    omega
  · by_cases mid : (e.j.data y u).core.val.addr.val = center e.j.s
    · left
      rw [mid,sub_self,abs_zero] at b
      exact_mod_cast b
    · right
      change r = decide (center e.j.s < (e.j.data y q).core.val.addr.val)
      rw [addr]
      change r = (if (e.j.data y u).core.val.addr.val = center e.j.s then _ else _) at way
      rw [ite_eq_right mid] at way
      exact way

/-- A cell at distance d is at least 3R d/20 ages old. -/
theorem ageFloor (seed : Seeded) (space : ∀ z, |z-y| ≤ 2*(e.j.M.B:ℤ) → coreGuard (installed g).plan e.j.n e.x z)
    (time : t ≤ e.stop) (live : (e.j.data y t).kind = .germ) :
    3*(e.j.s.plan.R*(centerDist (e.j.data y t).sprout.toCell).toNat) ≤ 20*(e.j.data y t).core.val.age.val := by
  have here : coreGuard (installed g).plan e.j.n e.x y := space y (by simp)
  suffices ∀ n, ∀ t : Time, ⌊t⌋₊ = n → t ≤ e.stop → (e.j.data y t).kind = .germ →
      3*(e.j.s.plan.R*(centerDist (e.j.data y t).sprout.toCell).toNat) ≤ 20*(e.j.data y t).core.val.age.val from
    this _ t rfl time live
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t date time live
    obtain ⟨u,less,early,_,step⟩ := priorHere (seed g e.j) here time (by rw [live];decide)
    have before : u ≤ e.stop := (le_self_add.trans early).trans time
    by_cases was : (e.j.data y u).kind = .germ
    · obtain ⟨addr,_,_⟩ := captured step was live
      have old := ih _ (date ▸ less) u rfl before was
      have older : (e.j.data y u).core.val.age.val ≤ (e.j.data y t).core.val.age.val := by
        rw [(readout step was live).2.1]; exact advances (i:=sight e.j y u) was
      have same : centerDist (e.j.data y t).sprout.toCell = centerDist (e.j.data y u).sprout.toCell := by
        exact congrArg (fun a : Address e.j.s => |a.val - center e.j.s|) addr
      rw [same]
      omega
    have dormant : (e.j.data y u).kind = .latent := by
      by_contra no
      by_cases vac : (e.j.data y u).kind = .vac
      · exact step.vacant vac (by rw [live]; decide)
      · exact was (noMembers seed g e y here u before ⟨vac,no⟩)
    rcases step.germ dormant live with fresh|⟨r,z,c,germ,near,copy⟩
    · have mid : (e.j.data y t).core.val.addr.val = center e.j.s :=
        congrArg (fun x => x.addr.val) fresh
      have zero : (centerDist (e.j.data y t).sprout.toCell).toNat = 0 := by
        change (|(e.j.data y t).core.val.addr.val - center e.j.s|).toNat = 0
        rw [mid]; simp
      rw [zero]; simp
    · let i := sight e.j y u
      have wish : (i.side r).2.sprout.wish (!r) = .germ := c.1.2.2
      have on : (i.side r).2.kind = .germ := germ
      have due : 3*(e.j.s.plan.R*((centerDist (i.side r).2.sprout.toCell).toNat+1)) ≤
          20*(i.side r).2.sprout.age.val := by
        rcases actualSide e.j y u r with vacancy|⟨w,close,_,eq⟩
        · change (i.side r).2 = _ at vacancy
          rw [vacancy] at on
          exact Kind.noConfusion on
        change (i.side r).2 = _ at eq
        rw [eq] at wish on ⊢
        refine (wishDue seed (space w ?_) before on wish).1
        rw [abs_le]
        cases r <;> simp only [Ten.nearSide,Bool.false_eq_true,ite_false,ite_true] at close <;> omega
      have same : (e.j.data y t).core.val = animate i.center.2.core.val (i.side r).2.core.val .germ z := copy
      have age : (e.j.data y t).core.val.age.val = (i.side r).2.core.val.age.val := by rw [same]; rfl
      have spot : (e.j.data y t).core.val.addr.val = z.val := by rw [same]; rfl
      have a := dist_toNat (e.j.data y t).sprout.toCell
      have b := dist_toNat (i.side r).2.sprout.toCell
      change _ = |(e.j.data y t).core.val.addr.val - center e.j.s| at a
      change _ = |(i.side r).2.core.val.addr.val - center e.j.s| at b
      have near : (i.side r).2.core.val.addr.val = z.val + sign r := near
      rw [spot] at a
      rw [near] at b
      have far : (centerDist (e.j.data y t).sprout.toCell).toNat ≤ (centerDist (i.side r).2.sprout.toCell).toNat + 1 := by
        zify
        rw [a,b]
        have one : |sign r| = 1 := by cases r <;> simp [sign]
        calc |z.val-center e.j.s| = |(z.val + sign r - center e.j.s) - sign r| := by ring_nf
          _ ≤ _ := (abs_sub _ _).trans_eq (by rw [one])
      have := Nat.mul_le_mul_left e.j.s.plan.R far
      rw [age]
      change _ ≤ 20*(i.side r).2.core.val.age.val at due
      omega

end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.ageFloor
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.wishDue
