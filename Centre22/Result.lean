module

public import Centre22.TwoExit
public import Centre22.RimRead

/-! §§19–20. A real earlier stamp either leads to two incompatible
departures at the same center, or allows a protected reading of the
natal word, including the auxiliary bits. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2300000

theorem centre_result : CentreGoal := by
  intro g j init seen e ord old renewed fresh spent noEarly dry window fork exits barrier reset
    post recent cone blank native shoulder phase twin wake pace retire spring debit recall₀ dawn
    span onset delay reach cross no prior source mass
  obtain ⟨c,last,owners⟩ := prior
  obtain ⟨young,_,gap|linked⟩ := source c last
  · obtain ⟨r,first,strike⟩ := gap
    exact (Centre.two_exit init spent last young first strike).elim
  obtain ⟨link,vacant,y,q,on,near,endAt,bad,_⟩ := linked
  apply Hinge.rim_read init last ⟨c,last,owners⟩ native no link vacant on near endAt bad
  intro loc
  have fee : 23*j.s.high ≤ Fifteen.splitT Fifteen.paidIsland j.s.high := by
    have p : Fifteen.splitN Fifteen.paidIsland = 19668 := by decide
    have b : Twelve.p₂ = 2838 := rfl
    rw [Fifteen.splitT,tau,p,b,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
  exact last.stamp.1.2.1 y loc q endAt (near.trans_le (add_le_add_right fee _)) bad

end
end Gacs.Paper.Frontier.Cradle.Glass
