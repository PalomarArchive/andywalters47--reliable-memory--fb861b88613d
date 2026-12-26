module

public import Gacs.Paper.S17.TicketRun

/-! §16.4 → §20.2. Repeated short links on an uninterrupted pair must become permanent. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

open Fifteen Gap15 Seventeen.Locus
namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d) {dir : Bool} {n i : ℕ}

/-- Three separated observations in a window of thirty-nine
upper dwells guarantee a lasting contact. The two endpoints
cannot pay for three different unmarked disruptions. -/
theorem three_contacts (f : funded j.s) (left : MemberRun j.A x a b)
    (right : MemberRun j.A (Gap15.near j.A x dir) a b)
    (warm : a+2*j.M.P.upper ≤ u) (sep : u+3*j.M.P.upper ≤ v)
    (later : v+3*j.M.P.upper ≤ t) (short : t ≤ u+39*j.M.P.upper) (tb : t ≤ b)
    (first : j.contact x dir u) (middle : j.contact x dir v) (last : j.contact x dir t) :
    j.contact x dir b := by
  have uv := (le_add_right le_rfl).trans sep
  have vt := (le_add_right le_rfl).trans later
  by_contra endNe
  obtain ⟨d₁,_,a₁,b₁,c₁⟩ := j.loss_ticket f left right warm (uv.trans (vt.trans tb)) first endNe
  obtain ⟨d₂,_,a₂,b₂,c₂⟩ := j.loss_ticket f left right (warm.trans uv) (vt.trans tb) middle endNe
  obtain ⟨d₃,last₃,a₃,b₃,c₃⟩ := j.loss_ticket f left right (warm.trans (uv.trans vt)) tb last endNe
  have pos : 0 ≤ j.M.P.upper := zero_le
  have l : a ≤ d₁ := by
    simp only [← NNReal.coe_le_coe,← NNReal.coe_lt_coe,NNReal.coe_add,NNReal.coe_mul,
      NNReal.coe_ofNat,NNReal.coe_zero] at warm a₁ pos ⊢
    linarith only [warm,a₁,pos]
  have p₁₂ : d₁ < d₂ := by
    simp only [← NNReal.coe_le_coe,← NNReal.coe_lt_coe,NNReal.coe_add,NNReal.coe_mul,
      NNReal.coe_ofNat] at b₁ sep a₂ ⊢
    linarith only [b₁,sep,a₂]
  have p₂₃ : d₂ < d₃ := by
    simp only [← NNReal.coe_le_coe,← NNReal.coe_lt_coe,NNReal.coe_add,NNReal.coe_mul,
      NNReal.coe_ofNat] at b₂ later a₃ ⊢
    linarith only [b₂,later,a₃]
  have e : d₃ < d₁+42*j.M.P.upper := by
    simp only [← NNReal.coe_le_coe,← NNReal.coe_lt_coe,NNReal.coe_add,NNReal.coe_mul,
      NNReal.coe_ofNat] at short a₁ b₃ ⊢
    linarith only [short,a₁,b₃]
  have unique {z : ℤ} (run : MemberRun j.A z a b) {i k : Time}
      (h : d₁ ≤ i) (lt : i < k) (g : k ≤ d₃) (ci : j.ticket z i) (ck : j.ticket z k) :
      False := by
    have bound := j.apart_tickets (run.during (l.trans h) lt.le (g.trans last₃)) ci ck lt
    exact e.not_ge ((add_le_add_left h _).trans (bound.trans g))
  rcases c₁ with cx|cy <;> rcases c₂ with dx|dy
  · exact unique left le_rfl p₁₂ p₂₃.le cx dx
  · exact c₃.elim (unique left le_rfl (p₁₂.trans p₂₃) le_rfl cx)
      (unique right p₁₂.le p₂₃ le_rfl dy)
  · exact c₃.elim (unique left p₁₂.le p₂₃ le_rfl dx)
      (unique right le_rfl (p₁₂.trans p₂₃) le_rfl cy)
  exact unique right le_rfl p₁₂ p₂₃.le cy dy

/-- A continuously present pair still split at the end had to
spend at least eleven consecutive upper dwells without contact
within the first forty-one. Every endpoint of this interval is
included, so one cannot hide a renewal on a boundary. -/
theorem no_hidden_loss (f : funded j.s) (left : MemberRun j.A x a b)
    (right : MemberRun j.A (Gap15.near j.A x dir) a b)
    (time : a+41*j.M.P.upper ≤ b) (gone : ¬j.contact x dir b) :
    ∃ v, a+2*j.M.P.upper ≤ v ∧ v+11*j.M.P.upper ≤ a+41*j.M.P.upper ∧
      ∀ u ∈ Set.Icc v (v+11*j.M.P.upper), ¬j.contact x dir u := by
  by_contra! none
  have a₀ : ∀ w : Time, a+2*j.M.P.upper ≤ w → w ≤ a+30*j.M.P.upper →
      ∃ t, t ∈ Set.Icc w (w+11*j.M.P.upper) ∧ j.contact x dir t := by
    intro w lo hi
    apply none w lo
    simp only [← NNReal.coe_le_coe,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_ofNat] at hi ⊢
    linarith
  have middle : a+2*j.M.P.upper ≤ a+16*j.M.P.upper :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have later : a+16*j.M.P.upper ≤ a+30*j.M.P.upper :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  obtain ⟨u,⟨fu,lu⟩,hit⟩ := a₀ _ le_rfl (middle.trans later)
  obtain ⟨v,⟨fv,lv⟩,hit'⟩ := a₀ _ middle later
  obtain ⟨t,⟨ft,lt⟩,hit''⟩ := a₀ _ (middle.trans later) le_rfl
  apply gone
  refine j.three_contacts f left right fu ?_ ?_ ?_ ?_ hit hit' hit''
  all_goals
    simp only [← NNReal.coe_le_coe,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_ofNat]
      at fu lu fv lv ft lt time ⊢
    linarith

end Stage

end
end Gacs.Paper.Frontier
