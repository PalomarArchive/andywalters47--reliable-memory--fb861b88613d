module

public import Gacs.Paper.Gap15.ClockScan

/-! G · §16.4 → §20.2. A clean observation with no early ordinary start must retain one specific old accepted packet across a whole sweep. The latest candidate at each intervening date is still supported by that packet. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}


namespace Stage.Pending
variable {p : Design} {δ : ℝ} {j : Stage p δ} (e : j.Pending)


def dim (u : Time) :=
  let T := windowEnd j.s u
  e.u ≤ u ∧ T ≤ e.v ∧ j.clearBand e.y u T ∧ ¬e.opens u T ∧
    (∀ t ∈ Set.Icc (u+3*j.s.high) T, ¬Nineteen.settled j.r j.h e.y t) ∧
    ∃ w, w < u+3*j.s.high ∧ captures j.r j.h e.y w ∧
      Nineteen.accepted j.r.tracks (Nineteen.block j.s j.L j.h e.y w) ∧
      ∀ t ∈ Set.Icc (u+3*j.s.high) T, ∃ z, Nineteen.last j.r j.h e.y z t ∧
        currentWord j.r j.h e.y w z

theorem dim_of_missing (room : 400000000 ≤ j.s.plan.R)
    (l : e.u ≤ u) (r : windowEnd j.s u ≤ e.v)
    (dry : j.clearBand e.y u (windowEnd j.s u)) (fail : ¬e.opens u (windowEnd j.s u)) :
    e.dim u := by
  let T := windowEnd j.s u
  have age (t : Time) (h : t ∈ Set.Icc (u+3*j.s.high) T) : ¬Nineteen.settled j.r j.h e.y t :=
    fun g => fail (e.start_from_settled room h.1 h.2 h.2 g)
  have on := e.watched.2.2.2.2
  have before : e.u ≤ T := l.trans le_self_add
  rw [←e.holds T before r] at on
  obtain ⟨v,last,⟨w,pick,good⟩,_⟩ := Nineteen.actual j.r j.h j.gridline on
  have old : w < u+3*j.s.high :=
    lt_of_not_ge fun late => age w ⟨late,pick.1.2.1.trans last.1⟩ pick.1.1.2.1
  exact ⟨l,r,dry,fail,age,w,old,pick.1.1,good,fun t h =>
    pick.recent j.gridline last (old.le.trans h.1) h.2⟩

theorem opens.extend (h : e.opens u t) (end' : t ≤ b) : e.opens u b := by
  obtain ⟨a,k,lo,hi,on,right,span,warm,low⟩ := h
  refine ⟨a,k,lo,hi,on,right,span.trans end',?_,low⟩
  exact fun w g l => warm _ ⟨g.1,l.le.trans span⟩ l


end Stage.Pending

end
end Gacs.Paper.Frontier
