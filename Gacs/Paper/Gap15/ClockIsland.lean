module

public import Gacs.Paper.Gap15.ClockReach
public import Gacs.Paper.S17.BandLink

/-! G · §16.4 → §20.2. Two physical hits in either arm during the paid interval are in the same lower island. The argument uses the full 2024 lifting rule and keeps its strict endpoints. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {r₀ : Time}

def protectedBand (o : ℤ) (r₀ a b : Time) :=
  ∀ z, j.reach o z → ∀ t, a < t+3*j.s.high → t ≤ b+3*j.s.high →
    Ten.active j.s.next.high r₀ t ∧ decoded j.r j.h z t ∉ j.U.L.bad

def strike (o : ℤ) (a b : Time) (x : ℤ) (u : Time) :=
  j.reach o x ∧ a < u+3*j.s.high ∧ u ≤ b+3*j.s.high ∧ j.h x u ∈ j.L.L.bad

theorem near_hit (paid : j.protectedBand o r₀ a b)
    (first : j.strike o a b x u) (second : j.strike o a b y v) :
    Restore.near (12*(j.s.B:ℤ)) x y ∧ v < u+15*j.s.high ∧ u < v+15*j.s.high := by
  obtain ⟨inside,lo,hi,hit⟩ := first
  obtain ⟨where₂,left,right,other⟩ := second
  obtain ⟨time,seen⟩ := paid _ inside _ lo hi
  have dates := common_time time (paid _ where₂ _ left right).1
  have close : Restore.near (Ten.grip (j.s.next.B:ℤ)) x y := by
    unfold reach at inside where₂
    unfold Restore.near Ten.grip;omega
  have cut : ¬ Nineteen.marked j.s j.L j.h x u :=
    fun w => seen ((marked_iff j.r j.h x u).mpr w)
  have own : Ten.point x u ∈ Ten.damage j.L.L.bad j.h := (Ten.damage_iff ..).mpr hit
  obtain ⟨I,island,base⟩ := Ten.removed_island own cut
  have adj : Ten.point y v ∈ I := by
    refine (Ten.far_iff ..).mp island.2.2 _ base _ ((Ten.damage_iff ..).mpr other) ⟨close,?_⟩
    change Ten.within (5*(Eleven.upper j.s.plan.R (j.s.n + 1) : ℝ)) (-(u:ℝ)) (-(v:ℝ))
    change Ten.within (5*((Eleven.upper j.s.plan.R (j.s.n + 1) : Time):ℝ)) (-(u:ℝ)) (-(v:ℝ)) at dates
    rwa [NNReal.coe_natCast] at dates
  have c := Ten.close_bounds (Ten.island_close island base adj)
  refine ⟨Ten.island_span island base adj,?_⟩
  have f : Ten.within (15*(j.s.high:ℝ)) (-(u:ℝ)) (-(v:ℝ)) := by
    unfold Level.high;rw [NNReal.coe_natCast];exact c.2
  obtain ⟨l,q⟩ := f
  simp only [← NNReal.coe_lt_coe,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_ofNat]
  constructor <;> linarith

/-- No timing statement about healing is used here. The two
untouched strips cost at most 36 lower upper-dwells between
their endpoints. The right endpoint may already exceed b. -/
theorem split_band (paid : j.protectedBand o r₀ a b) (ab : a ≤ b) :
    j.clearBand o a b ∨ ∃ p q, a ≤ p ∧ p ≤ b ∧ p ≤ q ∧ q ≤ p+36*j.s.high ∧
      (p = a ∨ j.clearBand o a p) ∧ j.clearBand o q b := by
  by_cases ok : j.clearBand o a b
  · exact .inl ok
  unfold clearBand at ok
  push Not at ok
  obtain ⟨x,loc,u,lo,hi,hit⟩ := ok
  let q := u+18*j.s.high
  have close {y : ℤ} {v : Time} (second : j.strike o a b y v) :
      v < u+15*j.s.high ∧ u < v+15*j.s.high :=
    (j.near_hit paid ⟨loc,lo,hi,hit⟩ second).2
  have before : a ≤ q :=
    lo.le.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) u)
  have safe : j.clearBand o q b := by
    intro y adj v l h d
    have w := (close (show j.strike o a b y v from ⟨adj,before.trans_lt l,h,d⟩)).1
    have wrong := l.trans (add_lt_add_left w (3*j.s.high))
    have eq : u+15*j.s.high+3*j.s.high = q := by unfold q;ring
    exact (lt_irrefl q) (wrong.trans_eq eq)
  by_cases early : u ≤ a+18*j.s.high
  · refine .inr ⟨a,q,le_rfl,ab,before,?_,.inl rfl,safe⟩
    exact (add_le_add_left early (18*j.s.high)).trans_eq (by ring)
  obtain ⟨p,eq⟩ := exists_add_of_le
    (show 18*j.s.high ≤ u from le_add_self.trans (le_of_not_ge early))
  rw [add_comm] at eq
  have left : a ≤ p := le_of_add_le_add_right ((le_of_not_ge early).trans_eq eq)
  have right : p ≤ b := by
    refine le_of_add_le_add_right (show p+3*j.s.high ≤ b+3*j.s.high from ?_)
    exact (add_le_add_right
      (mul_le_mul_of_nonneg_right (by norm_num : (3:Time) ≤ 18) zero_le) p).trans
      (eq.ge.trans hi)
  refine .inr ⟨p,q,left,right,le_self_add.trans (eq.ge.trans le_self_add),?_,.inr ?_,safe⟩
  · unfold q; rw [eq]; exact le_of_eq (by ring)
  intro y adj v l h d
  have w := (close (show j.strike o a b y v from
    ⟨adj,l,h.trans (add_le_add_left right _),d⟩)).2
  have wrong := w.trans_le (add_le_add_left h _)
  rw [eq,show p+3*j.s.high+15*j.s.high = p+18*j.s.high by ring] at wrong
  exact lt_irrefl _ wrong


end Stage

end
end Gacs.Paper.Frontier
