module

public import Mine.TracesFirm

/-! A refill whose donor was tied through to its end of the band for the four dwells before the birth is anchored
from its first dwell on: the donor, awake when it gave, lives on, its chain stays, and so does the new tie. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k m n : ℕ} {a b c g o s t u v w z E T : Time}
  {e : j.RecoveryWindow} {r : Rims j.s}

/-- The neighbour of pitch k on the side dir was tied through to that end of the band for the four dwells up
to a. -/
def backs (e : j.RecoveryWindow) (r : Rims j.s) (k : ℕ) (dir : Bool) (a : Time) : Prop :=
  ∀ z, a ≤ z+4*j.s.high → z ≤ a → if dir then e.toRight r (k+1) z else e.toLeft r (k-1) z

theorem Urgent.anchored_of_backs (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (lane : e.Bay r) (seen : e.planted r c (dusk j v)) 
    (kl : r.L ≤ k) (kr : k < r.R) (hw : w ≤ dusk j v) (h : e.Refill v k a t w) {dir : Bool}
    (grant : Restored j.A (Seventeen.baseAt j.A e.y k) dir u a t) (late : dawn j v+j.s.high ≤ g) (ga : g+5*j.s.high ≤ a)
    (loyal : e.unretired r v g w) (chain : e.backs r k dir a) : e.anchored r k a := by
  have ll := lane.l
  have hh := lane.h
  have on : k < j.s.Q := by omega
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have hp : (0:ℝ) < j.s.high := by exact_mod_cast pos
  have loss := q.refill_loss f init big lane seen hw kl kr le_rfl h
  have long : a+260*j.s.high < t := by
    obtain ⟨dir,u,born⟩ := h.born
    exact last_margin h.run (born_full f born).ge (q.loss_ready lane hw loss).1
  have big' {s t : Time} (st : s ≤ t) (z : Time) : z+s*j.s.high ≤ z+t*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right st zero_le) _
  have at₀ : a+4*j.s.high ≤ t := (big' (by norm_num) a).trans long.le
  have tw := h.act.before.le
  obtain ⟨Ev,W⟩ := q.world f init big lane seen hw late loyal
  -- the donor and the new tie
  have new : member j.A (Seventeen.baseAt j.A e.y k) a := h.run.live a ⟨le_rfl,h.run.first⟩
  obtain ⟨-,-,can,-,-⟩ := grant.born.issued new (j.protocol f).heal
  have gu : g ≤ u := by
    refine le_of_add_le_add_right (a:=j.s.high) (le_trans ?_ (ga.trans grant.short.le))
    simpa using big' (show (1:Time) ≤ 5 by norm_num) g
  have ab : v+45560*j.s.high ≤ dawn j v := big' (by norm_num) v
  have test := q.early_tests on ((tw.trans hw).trans (dusk_room j v))
  have du : dawn j v ≤ u := (le_self_add.trans late).trans gu
  have meet := (grant.parent j.ground (j.protocol f) (tests_narrow test (ab.trans du) le_rfl) grant.before h.run.first).2
  have da : dawn j v ≤ a := du.trans grant.before.le
  have keep {n : ℕ} (on' : n < j.s.Q) (eq : near j.A (Seventeen.baseAt j.A e.y k) dir = Seventeen.baseAt j.A e.y n) :
      ∀ z ∈ Set.Icc a (a+4*j.s.high), member j.A (Seventeen.baseAt j.A e.y n) z := by
    intro z hz
    have zw := (hz.2.trans at₀).trans tw
    rw [eq] at can
    by_cases band : r.L ≤ n ∧ n < r.R
    · refine q.lives f init big lane seen hw late loyal band.1 band.2 gu (grant.before.le.trans hz.1) zw ?_
        ((actor_kind _).symm.trans can.1) can.2.2.2.2.2.2.1
      calc z ≤ a+4*j.s.high := hz.2
        _ < u+j.s.high+4*j.s.high := add_lt_add_left grant.short _
        _ = u+5*j.s.high := by ring
        _ ≤ _ := big' (by norm_num) _
    exact q.outer seen on' (by omega) (da.trans hz.1) (zw.trans hw)
  have own (z) (hz : z ∈ Set.Icc a (a+4*j.s.high)) : member j.A (Seventeen.baseAt j.A e.y k) z :=
    h.run.live z ⟨hz.1,hz.2.trans at₀⟩
  have top {z : Time} (hz : z ≤ a+4*j.s.high) : z ≤ dusk j v := ((hz.trans at₀).trans tw).trans hw
  -- the chain behind the donor, from four dwells before the birth on
  have late' : (g:ℝ)+5*j.s.high ≤ a := by exact_mod_cast ga
  have end₀ : (a:ℝ)+4*j.s.high ≤ w := by exact_mod_cast at₀.trans tw
  have low : (g:ℝ) ≤ a-4*j.s.high := by linarith
  cases dir
  · right
    obtain ⟨n,rfl⟩ : ∃ n, k = n+1 := ⟨k-1,by omega⟩
    have left := keep (n:=n) (by omega) (prior_site j.A e.y n)
    intro z hz m ml mk
    rcases Nat.lt_or_ge m n with inner|last
    · have past (y : Time) (y₀ : a ≤ y+4*j.s.high) (y₁ : y ≤ a) : e.toLeft r n y := by
        have := chain y y₀ y₁
        simpa using this
      refine (left_iff (k:=n) (z:=z) (by omega)).mp (W.firm_left (x:=n) (s:=a-4*j.s.high) (E:=a+4*j.s.high)
        (by omega) low end₀ (fun y y₀ y₁ => ?_) (fun y y₀ y₁ => ?_) z ?_ (by exact_mod_cast hz.2)) m ml inner
      · obtain ⟨y,rfl⟩ := real_date (low.trans y₀)
        rcases le_total y a with old|new
        · have y₂ : (a:ℝ) ≤ y+4*j.s.high := by linarith
          have link := past y (by exact_mod_cast y₂) old (n-1) (by omega) (by omega)
          have m₁ := link.2.1
          rw [Nat.sub_add_cancel (by omega)] at m₁
          exact mem_iff.mpr m₁
        exact mem_iff.mpr (left y ⟨new,by exact_mod_cast y₁⟩)
      · obtain ⟨y,rfl⟩ := real_date (low.trans y₀)
        have y₂ : (a:ℝ) ≤ y+4*j.s.high := by linarith
        have y₃ : (y:ℝ) ≤ a := by linarith
        exact (left_iff (by omega)).mpr (past y (by exact_mod_cast y₂) (by exact_mod_cast y₃))
      have : (a:ℝ) ≤ z := by exact_mod_cast hz.1
      linarith
    obtain rfl : m = n := by omega
    exact ⟨left z hz,own z hz,q.link_stays f init big on da hz.1 (top hz.2)
      (fun y hy => left y ⟨hy.1,hy.2.trans hz.2⟩) (fun y hy => own y ⟨hy.1,hy.2.trans hz.2⟩) (joint_back.mpr meet)⟩
  left
  have right := keep (n:=k+1) (by omega) (forward_site j.A e.y k)
  intro z hz m km mr
  rcases Nat.lt_or_ge k m with inner|last
  · have past (y : Time) (y₀ : a ≤ y+4*j.s.high) (y₁ : y ≤ a) : e.toRight r (k+1) y := by
      have := chain y y₀ y₁
      simpa using this
    refine (right_iff (k:=k+1) (z:=z)).mp (W.firm_right (x:=(k+1:ℕ)) (s:=a-4*j.s.high) (E:=a+4*j.s.high)
      (by omega) low end₀ (fun y y₀ y₁ => ?_) (fun y y₀ y₁ => ?_) z ?_ (by exact_mod_cast hz.2)) m inner mr
    · obtain ⟨y,rfl⟩ := real_date (low.trans y₀)
      rcases le_total y a with old|new
      · have y₂ : (a:ℝ) ≤ y+4*j.s.high := by linarith
        exact mem_iff.mpr (past y (by exact_mod_cast y₂) old (k+1) le_rfl (by omega)).1
      exact mem_iff.mpr (right y ⟨new,by exact_mod_cast y₁⟩)
    · obtain ⟨y,rfl⟩ := real_date (low.trans y₀)
      have y₂ : (a:ℝ) ≤ y+4*j.s.high := by linarith
      have y₃ : (y:ℝ) ≤ a := by linarith
      exact right_iff.mpr (past y (by exact_mod_cast y₂) (by exact_mod_cast y₃))
    have : (a:ℝ) ≤ z := by exact_mod_cast hz.1
    linarith
  obtain rfl : m = k := by omega
  exact ⟨own z hz,right z hz,q.link_stays f init big (by omega) da hz.1 (top hz.2)
    (fun y hy => own y ⟨hy.1,hy.2.trans hz.2⟩) (fun y hy => right y ⟨hy.1,hy.2.trans hz.2⟩) (joint_contact.mpr meet)⟩
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.anchored_of_backs
