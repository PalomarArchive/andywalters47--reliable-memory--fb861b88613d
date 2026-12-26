module

public import Gacs.Paper.Control.Clocks
public import Gacs.Paper.S17.Skim
public import Gacs.Paper.Lift21.Calls

/-! §15.16 and §17.2. The same finite control letters supply the scan, protected growth, the two-phase deadline, and all rule projections of the final colony test. -/

@[expose] public section

namespace Gacs.Paper.Control

open MeasureTheory Eleven Twelve Thirteen Fourteen
open Fifteen Seventeen
open Ten (Input)
open scoped ENNReal
section

variable {s : Level} {i : Input (S s)} {d : D s}

/-- Every surviving call on the 14.3 guard spends one fast timer action. -/
theorem Follows.purging (a : Follows i d)
    (p : purgeAt (cells i) i.center.2.depth) (m : d.kind.live) :
    Fourteen.next i.center.2.death = some d.death := by
  obtain ⟨j,⟨l,n,c⟩,b⟩ := p
  exact a.countdown l m (.inr (.inr (.inl ⟨j,n,.inl c,b⟩)))

/-- Each surviving Member advert meets both the original eligibility test and the rear depth gate. -/
theorem Follows.ordered (a : Follows i d) (p : d.kind = .member) (j : Bool)
    (w : d.repair.wish j = .member) : requestMember (read i) j := by
  obtain ⟨x,rfl⟩ := a.on (by simp [p])
  rw [put_repair] at w
  simp only [D.repair,D.actor,assembled] at w
  by_cases c : wishStep i j = Kind.member
  · have h := (wish_member i j).mp c
    exact (Seventeen.priority _ _).mpr ⟨h.1,h.2.1⟩
  simp [c] at w

/-- A directed germ offer comes from this read's stage and size tests. -/
theorem Follows.germWants (a : Follows i d) (p : d.kind = .germ) (j : Bool)
    (w : d.repair.wish j = .germ) : Control.germWants i.center.2.sprout j := by
  obtain ⟨x,rfl⟩ := a.on (by simp [p])
  rw [put_repair] at w
  have raw : wishStep i j = .germ :=
    ((assembled i (change i)).other_bid j .germ (by decide) (by decide)).mp w
  by_contra r
  rw [wishStep,ite_eq_right r] at raw
  split_ifs at raw

/-- The integer comparison in the program is the active-germ inequality in local age units. -/
theorem activeGerm {x : Sprout s} {j : Bool} (p : germWants x j) :
    gActive x ((3/2)/s.high) := by
  refine ⟨p.2.1,?_⟩
  rw [Lift21.offset_units]
  have t : (10:ℝ)*x.age.val + s.plan.R*(x.size.val:ℝ) <
      10*x.stageEnd.val + 75*((p₂:ℝ)+1)*(centerDist x.toCell).toNat := by
    exact_mod_cast p.2.2.1
  unfold localCost
  simp only [← NNReal.coe_lt_coe,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_div,NNReal.coe_natCast,
    NNReal.coe_ofNat,NNReal.coe_one]
  linarith only [t]

variable (r : Rates s) (h : History ℤ (S s))

/-- The physical 14.3 clock after a live scan. -/
def purging : Purging (scene r h) where
  phase v := v.2.death.wait
  call _ _ _ q := (follows q).purging

/-- An exposed marked member spends a concurrent fast call, including after an arm loss. -/
theorem priorityKill : Seventeen.priorityKill (fields r h) (purging r h) :=
  fun _ _ q _ k v u m => raw_priority (follows q) k m u v

/-- Both the depth scan and the request suppression rule hold on the same control table. -/
theorem strict : Strict (fields r h) where
  watch _ _ _ q l j := (follows q).watch l j
  write _ _ j q p w := (follows q).ordered p j w

/-- Every germ attack used at the swept boundary has a genuine active pre-stop request. -/
theorem germOrders : Gap15.germOrders (scene r h) := by
  intro i z q p j w
  have v := (follows q).germWants p j w
  exact ⟨i.center.2.sprout,_,rfl,v.1,activeGerm v,v.2.2.2.1⟩

/-- The §17.2 conclusion on this control rule has only the four history groups left.
There is no extra assumption on grants, reception, clock writes or member update tables. -/
theorem control_colony (up : s.n ≠ 0) (g : Gap15.funded s) {x : ℤ} {b : Rims s} {a : Time}
    (k : AfterPurge (scene r h) (issuer r) (portal r) (fun v => v.2.raise) x b a) :
    addressed (scene r h) x (sewnAt (scene r h) a b) ∧
      sewnAt (scene r h) a b ≤ a+100000*(scene r h).M.P.upper :=
  Seventeen.colony (protocol r h g) (fills up r h) (writesFace r) k

end
end Gacs.Paper.Control
