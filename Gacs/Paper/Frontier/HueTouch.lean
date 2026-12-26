module

public import Gacs.Paper.Frontier.HueCross

/-! §21.12. A place which was touched once stays covered, so no cell is born there alone. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.FirstInk
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
open Control
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
noncomputable section
open Seventeen.Locus Gap15 Cradle Cradle.Glass Ribbon
open Stage Cradle.Splice Ridge
open FirstHue (byStart)
variable {p : Design} {δ : ℝ} (R : Gacs.Paper.Frontier.Rise p δ) {m q : ℤ} {b c t : Time}

theorem touchedWide (init : (lower R).startBirth) (near : |q-R.x| ≤ 5370*Lift21.big p.plan R.n)
    (touch : |m-q| < (B p.plan.R R.n:ℤ)) (on : (lower R).present m c) (after : c ≤ t) (date : byStart R t) :
    ∃ z, |z-q| < 3*(B p.plan.R R.n:ℤ) ∧ (lower R).present z t := by
  have wide : 23*B p.plan.R R.n ≤ B p.plan.R (R.n+1) := (Eleven.step p.plan.large R.n).bigW
  have pos : 0 < B p.plan.R R.n := (scales_pos p.plan.large R.n).1
  have near' := near
  unfold Lift21.big at near'
  rw [abs_le] at near'
  have safe : SelfOrg.safe (lower R).w (lower R).n q c t (9*B p.plan.R (lower R).n) := by
    intro z dist v high _
    change |z-q| ≤ 9*(B p.plan.R R.n:ℤ) at dist
    rw [abs_le] at dist
    have long : Eleven.upper p.plan.R R.n ≤ Eleven.upper p.plan.R (R.n+1) :=
      Nat.le_mul_of_pos_right _ (by have := large_factors p.plan.large R.n; omega)
    apply R.localInput.clean z _ _ v _ _
    · change R.x-Lift21.guard*(B p.plan.R (R.n+1):ℤ) ≤ z
      norm_num [Lift21.guard,C₂,Twelve.span₀]
      omega
    · change z < R.x+(Lift21.guard+2:ℤ)*B p.plan.R (R.n+1)
      norm_num [Lift21.guard,C₂,Twelve.span₀]
      omega
    · simp only [Lift21.endDate,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
      exact high.trans (add_le_add date (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr long) zero_le))
    exact (show (Lift21.endDate p.plan R.n:Time) <
      Lift21.Ysize p.plan R.n*(Eleven.upper p.plan.R R.n:Time) by
        exact_mod_cast Time19.Chase.paidToZero p.plan R.n).trans_le le_add_self
  have first : touches (shown p.orbit) (lower R).w (lower R).n q c :=
    ⟨m,_,touch,(lower R).display.mpr ⟨on,rfl⟩⟩
  have stays := SelfOrg.persistent (lower R).w (lower R).n p.orbit (lower R).ok.1
    (replenished (lower R) init) after safe (occupied_controls _ _ _ _ first)
  obtain ⟨z,d,close,seen⟩ := stays.1
  exact ⟨z,close,((lower R).display.mp seen).1⟩

/-- No cell is born alone where another cell once stood. -/
theorem openWide (init : (lower R).startBirth) (near : |q-R.x| ≤ 5370*Lift21.big p.plan R.n)
    (touch : |m-q| < ((lower R).s.B:ℤ)) (on : (lower R).present m c) (before : c < b) (date : byStart R b) :
    ¬Ten.isolatedBefore (lower R).M.L (lower R).M.B (lower R).h q b := by
  rintro ⟨r,ru,alone⟩
  obtain ⟨e,elow,eb⟩ := exists_between (max_lt ru before)
  obtain ⟨x,close,onx⟩ := touchedWide R init near touch on ((le_max_right _ _).trans elow.le) (eb.le.trans date)
  have cut := alone e ((le_max_left _ _).trans_lt elow) eb x onx
  have pos : (0:ℤ) < (lower R).M.B := by exact_mod_cast (lower R).M.width
  change |x-q| < 3*((lower R).M.B:ℤ) at close
  rw [abs_lt] at close
  have one : max x (q-2*((lower R).M.B:ℤ)) ∈
      Set.Ico (q-2*((lower R).M.B:ℤ)) (q+3*((lower R).M.B:ℤ)) := ⟨by omega,by omega⟩
  have two : max x (q-2*((lower R).M.B:ℤ)) ∈ Set.Ico x (x+((lower R).M.B:ℤ)) := ⟨by omega,by omega⟩
  exact Set.disjoint_left.mp cut one two

/-- `no_stranger` below the rise. -/
theorem no_stranger_low {o o' x y z w q : ℤ} {s v : Time} {d d' : Bool} (init : (lower R).startBirth) (up : (lower R).s.n ≠ 0)
    (late : (lower R).M.P.upper ≤ s) (near : |o-R.x| ≤ 5354*Lift21.big p.plan R.n) (date : byStart R v)
    (grid : ((lower R).s.B:ℤ) ∣ o'-o) (shift : |o'-o| ≤ ((lower R).s.Q:ℤ)*(lower R).s.B)
    (row : ∀ q, z < q → q < w → ∃ m, (lower R).present m s ∧ |m-q| < (lower R).s.B ∧ ((lower R).s.B:ℤ) ∣ m-o)
    (X : Trace (Rope (lower R) d o) (lower R).s.B x v z s) (Y : Trace (Rope (lower R) d' o') (lower R).s.B y v w s)
    (xq : x < q) (qy : q < y) (on : (lower R).present q v) (off : ¬((lower R).s.B:ℤ) ∣ q-o) : False := by
  have ratio : ((lower R).s.Q:ℤ)*(lower R).s.B = Lift21.big p.plan R.n := by
    exact_mod_cast (limits (lower R).s).1.symm
  have b0 : 0 ≤ (Lift21.big p.plan R.n:ℤ) := by positivity
  refine no_stranger (lower R) up late (V:=v) ?_ ?_ grid shift row le_rfl X Y xq qy on off
  · intro y hy a av
    rw [ratio] at hy
    refine strip_guard R ?_ date a av
    have := abs_sub_le y o R.x; omega
  intro q m c b hq bv _ cb pm touch _ _
  rw [ratio] at hq
  refine openWide R init ?_ touch pm cb (bv.trans date)
  have := abs_sub_le q o R.x; omega

#print axioms no_stranger_low
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.FirstInk
