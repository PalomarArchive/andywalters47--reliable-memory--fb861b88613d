module

public import Middle22.OrphanBand

/-! Under the rule "a dying cell lends no depth" the thin losses are settled: a refill lost thin comes at most 60000
dwells after dawn or after the loss of an original member. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k m n : ℕ} {a b c g o s t u v w z E T : Time}
  {e : j.RecoveryWindow} {r : Rims j.s}

section
variable (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
  (lane : e.Bay r) (seen : e.planted r c (dusk55 j v)) (lends : j.Lends) (Td : T ≤ dusk55 j v)
  (gd : dawn j v+j.s.high ≤ g) (loyal : e.centreUnretired r v g T)
include q f init big lane seen lends Td gd loyal

/-- The band is `Settled` from 46 dwells after the last retirement on. -/
theorem Urgent.settled (gs : g+133*j.s.high ≤ s) (ET : E+40*j.s.high ≤ T) :
    Front.Settled (r.L:ℤ) (r.R:ℤ) (j.s.high:ℝ) (s:ℝ) (E:ℝ) e.Mem e.Tie (e.CentreLost r v T g) := by
  have ll := lane.l
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have hp : (0:ℝ) < j.s.high := by exact_mod_cast pos
  have gs₀ : g ≤ s := le_self_add.trans gs
  constructor
  · intro n o y z Ln nR so oy yz zE gone stay
    obtain ⟨n,rfl⟩ : ∃ n' : ℕ, n = n' := ⟨n.toNat,by omega⟩
    obtain ⟨o,rfl⟩ := real_date so
    obtain ⟨y,rfl⟩ := real_date (so.trans oy)
    obtain ⟨z,rfl⟩ := real_date ((so.trans oy).trans yz)
    have zE' : z ≤ E := by exact_mod_cast zE
    refine (q.newborn_tied f init big lane seen lends Td gd loyal (k:=n) (o:=o) (s:=y) (E:=z) (by omega) (by omega)
      (gs.trans (by exact_mod_cast so)) (by exact_mod_cast oy) (by exact_mod_cast yz)
      ((add_le_add_left zE' _).trans ET) (fun x => gone (mem_iff.mpr x))
      (fun u hu => mem_iff.mp (stay u (by exact_mod_cast hu.1) (by exact_mod_cast hu.2)))).imp
        (fun G u l h => ?_) (fun G u l h => ?_)
    · obtain ⟨u,rfl⟩ := real_date l
      exact right_iff.mpr (G u ⟨by exact_mod_cast l,by exact_mod_cast h⟩)
    obtain ⟨u,rfl⟩ := real_date l
    exact (left_iff (by omega)).mpr (G u ⟨by exact_mod_cast l,by exact_mod_cast h⟩)
  · rintro n o t w so ow ⟨k,t,w,rfl,rfl,rfl,loss,gw⟩ gone
    obtain ⟨o,rfl⟩ := real_date so
    have so' : s ≤ o := by exact_mod_cast so
    have ow' : o < w := by exact_mod_cast ow
    have gone' : ¬member j.A (Seventeen.baseAt j.A e.y k) o := fun x => gone (mem_iff.mpr x)
    have dO : dawn j v ≤ o := le_self_add.trans (gd.trans (gs₀.trans so'))
    have ot : o < t := by
      by_contra! late
      refine gone' ?_
      unfold member
      rw [loss.act.held o late ow']
      exact loss.live
    have td := (loss.act.before.le.trans loss.stop).trans Td
    obtain ⟨-,-,a,oa,at₀,-,run,-,full⟩ := reborn f (q.early_tests (loss.hi.trans_le r.inside) (td.trans (dusk_room55 j v)))
      (q.old_young55 f init big (loss.hi.trans_le r.inside) td) loss.live
      ((stride (by norm_num) v).trans dO) ot.le gone'
    have long := last_margin run full.ge (q.loss_ready55 lane Td loss).1
    have h₁ : (a:ℝ)+260*j.s.high < t := by exact_mod_cast long
    have h₂ : (o:ℝ) < a := by exact_mod_cast oa
    have h₃ : (t:ℝ) < w := by exact_mod_cast loss.act.before
    linarith
  intro n c₀ Ln nR sc cE stay bare
  obtain ⟨n,rfl⟩ : ∃ n' : ℕ, n = n' := ⟨n.toNat,by omega⟩
  obtain ⟨c₀,rfl⟩ := real_date sc
  have sc' : s ≤ c₀ := by exact_mod_cast sc
  have cE' : c₀+271*j.s.high ≤ E := by exact_mod_cast cE
  obtain ⟨z,hz,G⟩ := q.bare_deep f init big lane seen lends Td gd loyal (k:=n) (s:=c₀) (by omega) (by omega)
    ((stride (by norm_num) g).trans (gs.trans sc')) (cE'.trans (le_self_add.trans ET))
    (fun z hz => mem_iff.mp (stay z (by exact_mod_cast hz.1) (by exact_mod_cast hz.2)))
    (fun z hz tie => bare z (by exact_mod_cast hz.1) (by exact_mod_cast hz.2) (by
      have := tie_iff.mpr tie
      rwa [show ((n-1:ℕ):ℤ)+1 = n by omega] at this))
  refine ⟨z,by exact_mod_cast hz.1,by exact_mod_cast hz.2,fun u l h => ?_⟩
  obtain ⟨u,rfl⟩ := real_date l
  exact right_iff.mpr (G u ⟨by exact_mod_cast l,by exact_mod_cast h⟩)
end
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
