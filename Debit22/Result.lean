module

public import Debit22.Round

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Debit
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier Damage
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c l : Time} {dye : Bool}


variable {e : j.New} {d s : Time} {scar : Fin 2 → ℕ}
open Stage.Doom

open Shoulder (Pick)
open Spine.Passage.Chain


theorem impression (init : j.startBirth) (noPace : ¬Pace j e)
    (case₀ : Debit j e) : sealedRead (g:=g) j e := by
  intro scar fits
  obtain ⟨x,b,c,X,z,owner,cluster,floor,margin,recent,near,close,blank,no⟩ := case₀
  have route : Spring.Route j e c X z x b := ⟨init,floor,margin,recent,cluster,owner⟩
  by_cases any : ∃ i < j.s.Q, Stage.inside j.s i 1000000000000000 ∧
      j.cleanStrip e.x i 1000000000000000 c e.v
  case neg =>
    have shield := route.collar fits
    exfalso
    apply noEmpty (g:=g) (j:=j) (o:=e.x) (t:=e.v) (scar:=scar)
    intro d f away k
    exact (any ⟨_,Scalar.inside (Ribbon.receiver305 g).scale f k,shield.2 f away k⟩).elim
  obtain ⟨i,on,mid,safe⟩ := any
  have long : b+130*Blank.cycleCost j < e.v :=
    lt_of_not_ge fun short => noPace ⟨x,b,owner,short⟩
  obtain ⟨q,n,stock⟩ := route.pick close
  have survey : Survey j e c X z x b q n := ⟨route,stock,no,long⟩
  exact (survey.exhausted ⟨near,close,blank,on,mid,safe⟩).elim

end
end Gacs.Paper.Frontier.Cradle.Glass.Debit

namespace Gacs.Paper.Frontier.Cradle.Glass
open Nineteen Stage WorkBand.Cycle WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 6000

theorem debit_print : DebitPrint := by
  intro g j init _ e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pace _ _ case₀
  exact Debit.impression init pace case₀

theorem restore_debit : DebitRest → SpringRest := by
  intro rest g j init seen e ord old renewed fresh spent noEarly dry window fork exits barrier reset
    post recent cone blank native shoulder phase twin wake pace retire spring
  by_cases yes : Debit j e
  · exact debit_print g j init seen e ord old renewed fresh spent noEarly dry window fork exits
      barrier reset post recent cone blank native shoulder phase twin wake pace retire spring yes
  exact rest g j init seen e ord old renewed fresh spent noEarly dry window fork exits
    barrier reset post recent cone blank native shoulder phase twin wake pace retire spring yes

theorem debit_result : DebitCheck := ⟨debit_print,restore_debit⟩

end
end Gacs.Paper.Frontier.Cradle.Glass
