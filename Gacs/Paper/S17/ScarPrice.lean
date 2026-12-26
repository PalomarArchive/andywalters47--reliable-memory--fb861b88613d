module

public import Gacs.Paper.S17.ScarTimer

/-! §17.2. Measure an actual departure back to the held member at the protected old shoulder. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

/-- Charge the first 160 upper dwells on one continuous member
column. Clipping both end dwells costs no more than two calls. -/
theorem opening_budget (run : MemberRun j.A x a b) (short : b ≤ a+160*j.s.high) :
    j.dieLeft x a ≤ j.dieLeft x b + 242 ∧
    tailRoom (j.occupant x a) ≤ tailRoom (j.occupant x b) + 242 := by
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite x x run.first
  have cap : g.n ≤ 242 := by
    by_contra! long
    have k : 241+1 < g.n := long
    have spend := interior_toll g run 241 k
    have d := le_of_add_le_add_left (spend.trans ((g.point k.le).2.1.trans short))
    have ratio : 2*j.s.high ≤ 3*j.s.low := (limits j.s).2.2.2.2
    have pos : 0 < j.s.low := j.M.P.pos
    change (↑(241:ℕ):Time)*j.s.low ≤ _ at d
    simp only [← NNReal.coe_le_coe,← NNReal.coe_lt_coe,NNReal.coe_mul,NNReal.coe_ofNat,
      NNReal.coe_natCast,NNReal.coe_zero] at d ratio pos
    norm_num at d
    linarith
  exact ⟨(j.spent_run run g (fun y => Fourteen.left y.death) spend_death).trans
    (Nat.add_le_add_left cap _),(j.spent_run run g (fun y => tailRoom y.core.val) tail_paid).trans
    (Nat.add_le_add_left cap _)⟩

/-- Extract the physical read for a switch out of the old member
column. Its input is the letter at max(a,u) even if sampled before a. -/
theorem outgoing (lt : a < t) (test : guard j.M j.A.h x t true)
    (sw : switch j.A.h x t)
    (live : ∀ v ∈ Set.Ico a t, member j.A x v) :
    ∃ u, PhysicalRead j.A x u t ∧ member j.A x u := by
  have g := j.ground.regular
  obtain ⟨i,y,h,_⟩ := Thirteen.prior g.finite (zero_le.trans_lt lt) sw
  have d := max_lt lt h.1
  have mem := live _ ⟨le_max_left a i,d⟩
  have old : (j.A.F (j.A.h x (max a i))).kind.live := by
    rw [show (j.A.F _).kind = .member from mem]
    trivial
  have occ := (j.ground.letters _ old).1
  change j.A.M.L.present (j.A.h x (max a i)) at occ
  rw [throughout g.right h (le_max_right _ _) d] at occ
  obtain ⟨u,k,v,p,eq,f⟩ := observation j.ground.tests g.right g.finite y h occ test
  have ub := (lt_add_of_pos_right u (div_pos j.A.M.P.pos (by norm_num) :
    0 < j.A.M.P.lower/4)).trans_le v
  refine ⟨u,⟨ub,p,f,fun _ e n => (throughout g.right h (k.le.trans e) n).trans eq.symm,
    fun _ r s sw' => s.not_ge (h.2.2 _ (k.trans r) sw')⟩,?_⟩
  unfold member at mem ⊢
  rw [throughout g.right h (le_max_right _ _) d,←eq] at mem
  exact mem
end Stage

end
end Gacs.Paper.Frontier
