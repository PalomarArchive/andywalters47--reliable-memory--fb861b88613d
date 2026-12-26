module

public import Gacs.Paper.Frontier.TraverseShadow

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
local notation "W₀" => (B p.plan.R (j.n+1):ℤ)
local notation "D₀" => (SelfOrg.due p.plan j.n n : Time)
variable {r v : Time} {k : ℕ}
namespace Shadow
variable {w : Time} (m : Shadow j x i a t)
include m

theorem rearNoMove (rear : Ten.nearSide B₀ x i y) (aw : a+H ≤ w) (ut : u ≤ t)
    (lo : w < u+H) :
    ¬Seventeen.moves (pulseRead (j.inputAt y u)) (j.data y u).depth := by
  have day : u ∈ Set.Icc a t := ⟨(lt_of_add_lt_add_right (aw.trans_lt lo)).le,ut⟩
  exact Control.no_correction (i:=j.inputAt y u) (j:=!i)
    (fun h => False.elim (Bool.noConfusion (h.symm.trans (facingOff rear (m.dark _ day) (m.on day)))))

/-- Every date well inside a dormant run sees a rear donor that
survives a further dwell. Re-read the hold to obtain its reserve. -/
theorem covered (au : a+4*H ≤ u) (ut : u ≤ t) :
    ∃ y, Ten.nearSide B₀ x i y ∧ ∀ r, u ≤ r → r ≤ u+H → r ≤ t → j.present y r := by
  have a2 : a+2*H ≤ u := (add_le_add_right (mul_le_mul_of_nonneg_right
    (by norm_num : (2:Time) ≤ 4) zero_le) _).trans au
  obtain ⟨w,_,wu,lag,act⟩ := m.readBack a2 ut
  have start : a+H ≤ w := by
    rw [←NNReal.coe_le_coe] at au ⊢
    rw [←NNReal.coe_lt_coe] at lag
    push_cast at au lag ⊢
    linarith [NNReal.coe_nonneg H]
  obtain ⟨_,y,near,_,_,info⟩ := m.obtainOrder wu start ut act
  refine ⟨y,near,?_⟩
  intro r ur limit rt
  have short : r ≤ w+25*H := by
    rw [←NNReal.coe_le_coe] at limit ⊢
    rw [←NNReal.coe_lt_coe] at lag
    push_cast at limit lag ⊢
    linarith [NNReal.coe_nonneg H]
  have e := still (j:=j) (x:=y) (b:=w) (solid info) (wu.trans ur) short
    (fun _ k l => m.shield _ (rearStrip (j:=j) near) _
      ⟨le_self_add.trans (start.trans k.le),l.trans rt⟩)
    (fun _ low hi _ => m.rearNoMove near start (hi.trans rt) low)
  exact (p.present j.n _).mpr e.1.1

/-- Two overlapping one-dwell holds must refer to the same physical
rear site. Consequently that site stays occupied for the entire tail. -/
theorem same (limit : a+4*H ≤ t) :
    ∃ y, Ten.nearSide B₀ x i y ∧ ∀ u ∈ Set.Icc (a+4*H) t, j.present y u := by
  obtain ⟨y,near,h⟩ := m.covered le_rfl limit
  refine ⟨y,near,?_⟩
  suffices ∀ k : ℕ, ∀ u ∈ Set.Icc (a+4*H) t, u ≤ a+4*H+(k:Time)*H → j.present y u by
    obtain ⟨k,l⟩ := exists_nat_gt (t / H)
    have f := (div_lt_iff₀ (j.M.P.pos.trans_le j.M.P.ordered)).mp l
    exact fun u d => this k u d (d.2.trans (f.le.trans le_add_self))
  intro k
  induction k with
  | zero =>
    intro u d low
    simp only [Nat.cast_zero,zero_mul,add_zero] at low
    exact h u d.1 (low.trans le_self_add) d.2
  | succ k ih =>
    intro u day bound
    let v := a+4*H+(k:Time)*H
    rcases le_total u v with e|e
    · exact ih _ day e
    have h0 : a+4*H ≤ v := le_self_add
    have vt := e.trans day.2
    obtain ⟨z,side,full⟩ := m.covered h0 vt
    have eq := single near side (m.on ⟨le_self_add.trans h0,vt⟩)
      (ih _ ⟨h0,vt⟩ le_rfl) (full _ le_rfl le_self_add vt)
    rw [eq]
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at bound
    exact full u e bound day.2

/-- The rear countdown runs even for an aligned dormant neighbour.
Its invisible port cannot reload the adjacency lock. -/
theorem announcedRear (rear : Ten.nearSide B₀ x i y)
    (alive : ∀ u ∈ Set.Icc (a+4*H) t, j.present y u)
    (low : a+4*H+612*H ≤ u) (high : u ≤ t) :
    Seventeen.settled ((j.data y u).req (!i)) := by
  let f := fun z : j.L.S => if j.M.L.present z then Seventeen.cost ((j.cell z).2.req (!i)) else 0
  have run : IntervalChecks j.M j.h y (a+4*H) u :=
    ⟨j.ok.2,j.ground.regular.right,j.ground.regular.finite,
      fun _ l r => alive _ ⟨l,r.trans high⟩,fun _ l r =>
        m.shield _ (rearStrip (j:=j) rear) _ ⟨le_self_add.trans l,r.trans high⟩⟩
  have g : acts j.M j.h y (a+4*H) u f := by
    intro b z l k w
    let c := j.physical _ _ _ w
    by_cases vz : j.M.L.present z
    case neg => exact .inl (ite_eq_right vz)
    have o := (p.present j.n _).mp vz
    have h := c.request ((p.present j.n _).mp (run.occupied _ l k)) o (!i)
    have day : b ∈ Set.Icc a t := ⟨le_self_add.trans l,k.trans high⟩
    have dark := facingOff rear (m.dark _ day) (m.on day)
    have blank := facingVac rear (m.dark _ day) (m.on day)
    change ((j.cell z).2.req (!i)) = guardedStep ((j.inputAt y b).adjacent (!i))
      (decide (((j.inputAt y b).side (!i)).2.kind ≠ .vac)) _ _ at h
    rw [dark,guarded_free _ _ (.inr (by simp [blank]))] at h
    simp only [f,ite_eq_left vz,ite_eq_left (run.occupied _ l k)]
    rw [h]
    exact Seventeen.service _ _
  have done := Fourteen.ready run (work:=f) (N:=611) (fun z => by
    unfold f; split
    · exact (Seventeen.info _).1
    · decide) g (by norm_num [tau]; exact low)
  rw [show f (j.h y u) = Seventeen.cost ((j.data y u).req (!i)) from
    ite_eq_left (run.occupied _ (le_self_add.trans low) le_rfl)] at done
  exact (Seventeen.info _).2.mp done

end Shadow

end Traverse

end
end Gacs.Paper.Frontier
