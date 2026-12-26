module

public import Chan.Settle
public import Channel.High

/-! **No growth cell stands in the first ages.** A growth cell whose age is not above `growAt` never fills its timer
(`Control.early`), so it is gone after 266 periods. On a strip on which the arm cells of the row stay below `growAt` there is
therefore no growth cell late, whatever stood there at the start. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Chan
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Control Gap15 SelfOrg
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage
open Ten (Input Rob)
open scoped Classical ENNReal
noncomputable section
set_option linter.unusedSectionVars false

section time
variable {s : Level} [Wide s] {S D : Type} {M : Rob S D} {z : Law s M} {h : History ℤ S} {x : ℤ} {t e : Time} {k : Bool}

theorem growth_live {i : Control.D s} (g : i.kind = .growth k) : i.kind.live := by
  rw [g]; exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩

/-- A young growth cell is charged. -/
theorem young_charged {i : Input (Control.S s)} (g : i.center.2.kind = .growth k) (a : i.center.2.core.val.age.val ≤ growAt s) :
    charged i :=
  .inl ⟨by rw [g]; exact fun h => Kind.noConfusion h,.inr (.inr ⟨⟨k,g⟩,a⟩)⟩

/-- **A growth cell does not stay young for 266 periods.** -/
theorem young_gone (pass : passed M h) (r : rightConstant h) (f : finiteSwitches h)
    (gx : ∀ τ, e ≤ τ → τ ≤ t → guard M h x τ true)
    (on : ∀ τ, e ≤ τ → τ ≤ t → (z.at' h x τ).kind = .growth k ∧ (z.at' h x τ).core.val.age.val ≤ growAt s) :
    ¬e+266*M.P.upper ≤ t := by
  intro long
  have et : e ≤ t := le_self_add.trans long
  let F : S → ℕ := fun v => if (z.cell v).2.kind = .growth k ∧ (z.cell v).2.core.val.age.val ≤ growAt s then Fourteen.left (z.cell v).2.death else 0
  have run : IntervalChecks M h x e t := ⟨pass,r,f,fun τ l g => (z.present _).mpr (growth_live (on τ l g).1).1,gx⟩
  have act : acts M h x e t F := by
    intro τ w l g made
    by_cases c : (z.cell w).2.kind = .growth k ∧ (z.cell w).2.core.val.age.val ≤ growAt s
    · right
      have o := z.writes (h := h) (x := x) (b := τ) (run.occupied τ l g) made
      have ch : charged (z.look h x τ) := young_charged (on τ l g).1 (on τ l g).2
      have tm := o.timer (growth_live (on τ l g).1) (growth_live c.1)
      unfold timerOut at tm
      rw [ite_eq_left ch] at tm
      have := Fourteen.drops _ (by decide : 0 < p₁) tm
      have p : (z.cell (h x τ)).2.kind = .growth k ∧ (z.cell (h x τ)).2.core.val.age.val ≤ growAt s := on τ l g
      have e' : Fourteen.left (z.look h x τ).center.2.death = Fourteen.left (z.cell (h x τ)).2.death := rfl
      change F w < F (h x τ)
      dsimp only [F]
      rw [ite_eq_left c,ite_eq_left p]
      omega
    · exact .inl (ite_eq_right c)
  have zero : F (h x t) = 0 := ready run (N := 265) (fun v => by
    have := (left_le (z.cell v).2).2
    dsimp only [F]; split_ifs <;> omega) act (by
    refine le_trans (le_of_eq ?_) long
    rw [tau]; push_cast; ring)
  have p : (z.cell (h x t)).2.kind = .growth k ∧ (z.cell (h x t)).2.core.val.age.val ≤ growAt s := on t et le_rfl
  dsimp only [F] at zero
  rw [ite_eq_left p] at zero
  have := (left_le (z.cell (h x t)).2).1
  omega

end time

section stage
variable {p : Design} {d : ℝ} {j : Stage p d} {x z : ℤ} {a N n m : ℕ} {lo : Time} {D : Bool}

/-- **A growth cell late on a clean site is old.** -/
theorem growth_old (L : Law j.s j.M) (cell : L.cell = j.cell) (S : Ext.Site j x a N) (late : 267*highN j.s ≤ n) (nN : n ≤ N)
    (gr : (j.data x (date a n)).kind = .growth D) : growAt j.s < Ext.ageOf j x (date a n) := by
  have : Wide j.s := ⟨(Ext.room S.fund).1⟩
  have H := highN_pos j
  by_contra! low
  obtain ⟨m,hm⟩ : ∃ m, m+266*highN j.s = n := ⟨n-266*highN j.s,by omega⟩
  have on : Ext.wing j x D (date a n) := .inr gr
  by_cases all : ∀ i, m ≤ i → i ≤ n → Ext.wing j x D (date a i)
  · have data_eq : ∀ y q, L.at' j.h y q = j.data y q := fun y q => by unfold Law.at'; rw [cell]
    refine young_gone (z := L) (h := j.h) (x := x) (k := D) (e := date a m) (t := date a n) j.ok.2 j.ground.regular.right j.ground.regular.finite
      (fun τ l g => (S.tests x (.inl rfl) τ (((date_le.mpr (Nat.zero_le _)).trans l).trans le_self_add) (g.trans (date_le.mpr nN))).2)
      (fun τ l g => ?_) ?_
    · obtain ⟨i,i0,i1,_,eq⟩ := at_date l g
      have same : j.data x τ = j.data x (date a i) := by unfold Stage.data; rw [eq x]
      rw [data_eq,same]
      have kd := S.kind_keep (m := i) (n := n) i1 nN fun q u v => all q (by omega) v
      have ad := S.keeps (m := i) (n := n) i1 nN fun q u v => Ext.wing_arm (all q (by omega) v)
      exact ⟨(kd.symm.trans gr : (j.data x (date a i)).kind = .growth D),ad.2.trans low⟩
    · rw [← hm,date_add]
      push_cast
      rw [high_cast]
      rfl
  · push Not at all
    obtain ⟨i,mi,iN,off⟩ := all
    exact absurd (growth_high S (n₀ := i) (by omega) off iN nN gr) (not_lt.mpr low)

/-- **No growth cell stands beyond a row in its first ages**, whatever stood there before. -/
theorem _root_.Gacs.Paper.SteadyBirth.Clean.growthless (L : Law j.s j.M) (cell : L.cell = j.cell) (C : Clean j z a N) (A : armSites j z a N)
    (dry : j.rimClear z lo (date a N)) (l : lo+j.s.high < date a 0) (K : 4096 ≤ j.s.plan.K) (wide : 160000000000000000 ≤ j.s.Q)
    (late : bareN j ≤ n) (nN : n ≤ N)
    (root : ∀ i, i ≤ n → Ext.rootAt j (endOf j z D) D a i → Ext.ageAt j (endOf j z D) D a 0 i ≤ growAt j.s)
    (on : Ext.onAt j (endOf j z D) D a m n) : (j.data (Ext.spot j (endOf j z D) D (m:ℤ)) (date a n)).kind = .channel D := by
  have q := (stages j.s).1
  have rm := Ext.wing_far on.1
  have rm' := on.2
  obtain ⟨n₁,l1,l2,low⟩ := C.low_date A dry l K wide (late.trans nN) D
  have H := highN_pos j
  have big : 210*(266*highN j.s) ≤ j.s.Q*(266*highN j.s) := Nat.mul_le_mul_right _ q
  have ag := arms_low (fun k kQ => A D k kQ) l1 low (n := n) (by omega) nN (fun i _ u h => root i u h) n (by omega) le_rfl m on
  rcases on.1 with ch|gr
  · exact ch
  have old := growth_old L cell (A D m (by omega)) (n := n) (by omega) nN gr
  unfold Ext.ageAt at ag
  omega

end stage

end
end Gacs.Paper.SteadyBirth.Chan
