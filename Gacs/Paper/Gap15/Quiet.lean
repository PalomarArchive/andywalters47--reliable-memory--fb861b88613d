module

public import Gacs.Paper.Gap15.Sector
public import Gacs.Paper.S17.OldSite
public import Gacs.Paper.Gap15.StepOut

/-! G → F. Columns and switch views on a strip which need only be clear during the charged interval. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {i k : ℕ}

/-- Complete support of the column and its adjacent-donor tests,
including the inputs just before the interval starts. -/
def Quiet (s : Level) (L : Layer) (h : History ℤ L.S) (y : ℤ) (a b : Time) :=
  ∀ z, |z-y| ≤ 6*(s.B:ℤ) → ∀ t, a < t+5*s.high → t ≤ b+3*s.high → h z t ∉ L.L.bad

theorem Quiet.inside (q : Quiet s L h y a b) (l : a ≤ u) (e : v ≤ b) : Quiet s L h y u v :=
  fun z m t f g => q z m t (l.trans_lt f) (g.trans (add_le_add_left e _))

namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d)
/-- A §14 guard lies at most 4.1 pitches beyond its center.
The adjacent switch also costs at most one pitch. -/
theorem quiet_test (q : Quiet j.s j.L j.h y a b)
    (ready : 2*j.s.high ≤ a) (side : |x-y| ≤ (j.s.B:ℤ))
    (old : a < u+j.s.high) (now : u ≤ b) :
    Fifteen.tested j.A ⟨x,u⟩ ∧ Fourteen.guard j.M j.h x u true := by
  have g : Fourteen.guard j.M j.h x u true := by
    apply Fourteen.cover
    rintro t l e ⟨z,w,k⟩
    change z ∈ Ten.I j.s.B x true at w
    rw [Ten.in_I] at w
    simp only [ite_true] at w
    rw [abs_le] at side
    refine q z (by rw [abs_le];omega) t ?_ (e.trans (add_le_add_left now _)) k
    change u < t+4*j.s.high at l
    calc a < u+j.s.high := old
         _ < t+4*j.s.high+j.s.high := add_lt_add_left l _
         _ = _ := by ring
  have long : j.M.P.upper < u := by
    change j.s.high < u
    rw [two_mul] at ready
    exact lt_of_add_lt_add_right (ready.trans_lt old)
  exact ⟨⟨fun _ small => (long.not_ge small).elim,fun _ => g⟩,g⟩

theorem quiet_column (q : Quiet j.s j.L j.h y a b) (ready : 2*j.s.high ≤ a) :
    Column j.A y a b := by
  have l : j.s.high ≤ a := le_self_add.trans ((two_mul j.s.high).symm.le.trans ready)
  refine ⟨j.ground,rfl,rfl,rfl,l,?_,?_⟩
  · exact fun _ k _ => j.quiet_test q ready (by simp) (k.1.trans_le le_self_add) k.2
  intro dir u k v w f
  have side : |Gap15.near j.A y dir-y| ≤ (j.s.B:ℤ) := by
    change |Ten.shift y dir j.s.B-y| ≤ _
    cases dir <;> simp [Ten.shift,sub_eq_add_neg,add_right_comm]
  exact j.quiet_test q ready side (k.1.trans_lt f) (w.trans k.2)

theorem quiet_see (q : Quiet j.s j.L j.h y a b) (ready : 2*j.s.high ≤ a)
    (l : a ≤ t) (e : t ≤ b) : Gap15.viewed j.A y t := by
  intro v k g
  exact j.quiet_test q ready (by simp) (l.trans_lt g) (k.trans e)

end Stage

end
end Gacs.Paper.Frontier
