module

public import Gacs.Paper.Frontier.TraverseEdge
public import Gacs.Paper.S14.Recent

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal Control
noncomputable section

namespace Traverse
open Control Stage
set_option maxHeartbeats 820000
variable {p : Design} {δ : ℝ} {j : Stage p δ} {x y z : ℤ} {a t b u : Time} {i : Bool} {n : ℕ}
local notation "H" => j.M.P.upper
local notation "L" => j.M.P.lower
local notation "B₀" => j.M.B

/-- Recover the actual last switch without assuming that the issuer
was present at the beginning of the test, or that its whole past is clean. -/
theorem stamp (time : a+H ≤ t)
    (guarded : ∀ v ∈ Set.Icc a t, Fourteen.guard j.M j.h y v true)
    (on : j.present y t) :
    ∃ v, a < v ∧ v ≤ t ∧ t < v+H ∧ switch j.h y v ∧ j.h y t = j.h y v := by
  have reg : Regular j.M.L.vacancy j.M.B j.h := j.ground.regular
  obtain ⟨v,vt,sw,eq,high⟩ := Thirteen.latest reg.right reg.finite y t
  have lag : t < v+H := by
    by_contra! h
    have up : Fourteen.up j.M j.h y t := by
      intro u ut l
      have law : j.h y t = j.h y u := by
        by_contra diff
        obtain ⟨w,uw,wt,changed⟩ := Thirteen.change_between reg.right ut diff
        have vu := le_of_add_le_add_right (h.trans l)
        exact (vu.trans_lt uw).not_ge (high w wt changed)
      rw [← law]
      exact on
    obtain ⟨w,wt,tw,f⟩ := Fourteen.last_switch j.ok.2 up
      (fun r rt tr => guarded _ ⟨(lt_of_add_lt_add_right (time.trans_lt tr)).le,rt⟩)
      (le_add_self.trans time)
    exact tw.not_ge ((add_le_add_left (high w wt f) _).trans h)
  exact ⟨v,lt_of_add_lt_add_right (time.trans_lt lag),vt,lag,sw,eq⟩

theorem priorEffect (late : H < a) (time : a+H ≤ t)
    (guarded : ∀ v ∈ Set.Icc a t, Fourteen.guard j.M j.h y v true)
    (on : j.present y t) (old : ¬Control.firstRead (j.data y t)) :
    ∃ q, q+L/4 ≤ t ∧ t < q+2*H ∧ Follows (j.inputAt y q) (j.data y t) := by
  obtain ⟨v,av,vt,lag,sw,eq⟩ := stamp time guarded on
  have check := guarded _ ⟨av.le,vt⟩
  have reg : Regular j.M.L.vacancy j.M.B j.h := j.ground.regular
  obtain ⟨w,stamp0,seq,_⟩ := Thirteen.prior reg.finite (zero_le.trans_lt av) sw
  have start : j.present y w := by
    by_contra empty
    have born : Ten.birth j.M.L j.h y v :=
      ⟨(show j.M.L.present (j.h y v) from eq ▸ on),j.h y w,
         ⟨w,seq.1,fun _ b c => Fourteen.throughout reg.right seq b.le c⟩,empty⟩
    apply old
    unfold Stage.data
    rw [eq]
    exact Stage.initialized (Stage.late_valid (late.trans av) check born) born
  obtain ⟨u,_,early,last,_,act⟩ := Fourteen.observation j.ok.2 reg.right reg.finite stamp0 seq start check
  refine ⟨u,early.trans vt,?_,?_⟩
  · rw [two_mul,←add_assoc]
    exact lag.trans (add_lt_add_left last _)
  unfold Stage.data
  rw [eq]
  exact j.physical _ _ _ act

end Traverse

end
end Gacs.Paper.Frontier
