module

public import Bind22.EndTwo
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! The worn dates with a full row before them, over the reals, in the shape of the hypotheses `apart` and `few` of
`Front.quiet_before`: the third of three is 1,525,000 dwells after the first, so a stretch of 3,050,000 dwells holds
at most four. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15 Support
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {r : Rims j.s} {i : ℕ} {a b t v : Time}

/-- A real date that is a worn date with a full row before it. -/
def wornReal (e : j.RecoveryWindow) (r : Rims j.s) (v : Time) (x : ℝ) : Prop :=
  ∃ o : Time, (o:ℝ) = x ∧ e.wornFull r v o

/-- `apart`: of three such dates the third is 1,525,000 dwells after the first. -/
theorem Urgent.worn_apart (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (clear : e.nearClear r) (edge : r.L = 0 ∨ r.R = j.s.Q) (out : e.heldFlanks r a t)
    (budget : t ≤ v+60000000*j.s.high) {s₀ T : ℝ} (top : T ≤ (t:ℝ)) :
    ∀ x y z, e.wornReal r v x → e.wornReal r v y → e.wornReal r v z → s₀ < x → x < y → y < z → z ≤ T →
      x+1525000*(j.s.high:ℝ) ≤ z := by
  rintro _ _ _ ⟨o₁,rfl,w₁⟩ ⟨o₂,rfl,w₂⟩ ⟨o₃,rfl,w₃⟩ _ lt₁ lt₂ zT
  by_contra! near
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have rpos : (0:ℝ) < j.s.high := NNReal.coe_pos.mpr pos
  have low : 300*j.s.high ≤ o₁ := by
    obtain ⟨s,g,c,b',k,h,_⟩ := w₁
    refine le_trans ?_ (le_self_add.trans h.long)
    refine le_trans ?_ h.base
    exact (mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans le_add_self
  obtain ⟨u,hu⟩ := exists_add_of_le low
  have ur : (o₁:ℝ) = 300*(j.s.high:ℝ)+(u:ℝ) := by exact_mod_cast congrArg (fun x : Time => (x:ℝ)) hu
  have all : ∀ o ∈ ({o₁,o₂,o₃} : Finset Time),
      e.wornFull r v o ∧ u < o ∧ o ≤ u+1525300*j.s.high ∧ o ≤ t := by
    intro o ho
    simp only [Finset.mem_insert,Finset.mem_singleton] at ho
    rcases ho with rfl|rfl|rfl
    · refine ⟨w₁,real_lt.mpr ?_,real_le.mpr ?_,real_le.mpr ?_⟩ <;> push_cast <;> linarith
    · refine ⟨w₂,real_lt.mpr ?_,real_le.mpr ?_,real_le.mpr ?_⟩ <;> push_cast <;> linarith
    · refine ⟨w₃,real_lt.mpr ?_,real_le.mpr ?_,real_le.mpr ?_⟩ <;> push_cast <;> linarith
  have two := q.worn_two f init big clear edge out budget all
  have three : ({o₁,o₂,o₃} : Finset Time).card = 3 :=
    Finset.card_eq_three.mpr ⟨o₁,o₂,o₃,(real_lt.mpr lt₁).ne,(real_lt.mpr (lt₁.trans lt₂)).ne,(real_lt.mpr lt₂).ne,rfl⟩
  omega

/-- `few`: at most four such dates in a stretch of 3,050,000 dwells. -/
theorem Urgent.worn_few (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (clear : e.nearClear r) (edge : r.L = 0 ∨ r.R = j.s.Q) (out : e.heldFlanks r a t)
    (budget : t ≤ v+60000000*j.s.high) {s₀ T : ℝ} (top : T ≤ (t:ℝ)) (span : T ≤ s₀+3050000*(j.s.high:ℝ)) :
    ∀ S : Finset ℝ, (∀ o ∈ S, e.wornReal r v o ∧ s₀ < o ∧ o ≤ T) → S.card ≤ 4 := by
  intro S all
  by_contra! many
  obtain ⟨S',sub,five⟩ := Finset.exists_subset_card_eq (show 5 ≤ S.card by omega)
  let O := S'.orderEmbOfFin five
  have mem (n : Fin 5) : O n ∈ S := sub (Finset.orderEmbOfFin_mem S' five n)
  have ap := q.worn_apart f init big clear edge out budget (s₀:=s₀) top
  have one := ap _ _ _ (all _ (mem 0)).1 (all _ (mem 1)).1 (all _ (mem 2)).1 (all _ (mem 0)).2.1
    (O.strictMono (by decide)) (O.strictMono (by decide)) (all _ (mem 2)).2.2
  have two := ap _ _ _ (all _ (mem 2)).1 (all _ (mem 3)).1 (all _ (mem 4)).1 (all _ (mem 2)).2.1
    (O.strictMono (by decide)) (O.strictMono (by decide)) (all _ (mem 4)).2.2
  have lo := (all _ (mem 0)).2.1
  have hi := (all _ (mem 4)).2.2
  linarith

end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
