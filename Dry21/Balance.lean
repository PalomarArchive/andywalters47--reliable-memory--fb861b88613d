module

public import Gacs.Paper.Gap15.ClockPriorRun

/-! §16.4. Start the balance later than the phase origin, using the
same paid calls and actual reads. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage.Intact
variable {p : Design} {e : ℝ} {j : Stage p e}
  {o x y : ℤ} {a b c t u v w : Time} {i k d : ℕ}
  (r : j.Intact o a b)


def laterInitial (j : Stage p e) (o : ℤ) (a b c t : Time) :=
  ∀ x v, c ≤ v → v ≤ EarlyStrip.margin j c → v ≤ b →
    j.priorCell o a ⟨x,v⟩ → splitBalance j.r j.h t ⟨x,v⟩ (j.calls x v)

include r
theorem laterConsult (ac : a ≤ c) (base : laterInitial j o a b c t)
    (lo : c ≤ v) (hi : v ≤ b) (now : j.priorCell o a ⟨x,v⟩)
    (seen : ∀ w, c ≤ w → w ≤ v → switch j.h x w →
      j.priorCell o a ⟨x,w⟩ → splitBalance j.r j.h t ⟨x,w⟩ (j.calls x w)) :
    splitBalance j.r j.h t ⟨x,v⟩ 0 := by
  by_cases h : v ≤ EarlyStrip.margin j c
  · exact (base x v lo h hi now).at_read le_self_add (march_range _).1 rfl rfl
  have early := EarlyStrip.deep (lt_of_not_ge h)
  have g : c+2*j.s.high < v := lt_of_not_ge early
  rw [two_mul,← add_assoc] at g
  obtain ⟨_,lt,rem,stamp⟩ := Gap15.recent_live j.ground
    (j.clear_view r.dry _ _ (fun h => early (h.trans (add_le_add_left ac _))) hi now.1) now.1.1 (le_add_self.trans g.le)
  obtain ⟨s,sv,sw,eq,last⟩ := Thirteen.latest j.ground.regular.right j.ground.regular.finite x v
  have near : v < s+j.s.high := rem.trans_le (add_le_add_left (last _ lt stamp) _)
  have paid := seen s (le_self_add.trans (le_of_add_le_add_right (g.le.trans near.le))) sv sw
  obtain ⟨same,_,level,rad⟩ := j.data_eq eq 0
  have before : j.priorCell o a ⟨x,s⟩ := by
    refine ⟨?_,?_,now.2.2.prev sv level⟩
    · simpa only [resident,same] using now.1
    rw [← same]
    exact now.2.1
  exact (paid before).at_read near.le (march_range _).1 level.symm rad.symm


theorem laterCarry (ac : a ≤ c) (base : laterInitial j o a b c t)
    (lo : c ≤ v) (hi : v ≤ b) (sw : switch j.h x v) (now : j.priorCell o a ⟨x,v⟩) :
    splitBalance j.r j.h t ⟨x,v⟩ (j.calls x v) := by
  obtain ⟨n,rfl⟩ := switches_integer j.gridline sw
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    rcases le_or_gt (n:Time) (EarlyStrip.margin j c) with small|late
    · exact base x n lo small hi now
    have initialLate : EarlyStrip.margin j a < (n:Time) :=
      (add_le_add_left ac _).trans_lt late
    have pos : (0:Time) < n := zero_le.trans_lt late
    obtain ⟨w,stamp,next,_⟩ := Thirteen.prior j.ground.regular.finite pos sw
    obtain ⟨here,lag,_⟩ := j.late_prior r.dry (EarlyStrip.deep initialLate) hi now.1 next
    obtain ⟨_,g⟩ := j.clear_view r.dry _ _ (EarlyStrip.deep initialLate) hi now.1 n le_rfl
      (lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered))
    obtain ⟨u,wu,un,lim,_,hit⟩ := observation j.ground.tests j.ground.regular.right
      j.ground.regular.finite stamp next here g
    have early : u < n := (lt_add_of_pos_right _ (by
      have := j.M.P.pos; positivity : 0 < j.M.P.lower/4)).trans_le un
    have before : c ≤ w := le_self_add.trans (EarlyStrip.old late lag).le
    have prev (y : ℤ) (m : Time) (first : c ≤ m) (short : m < n)
        (h : switch j.h y m) (p : j.priorCell o a ⟨y,m⟩) : splitBalance j.r j.h t ⟨y,m⟩ (j.calls y m) := by
      obtain ⟨l,rfl⟩ := switches_integer j.gridline h
      exact ih l (by exact_mod_cast short) first (short.le.trans hi) h p
    have near (y : ℤ) (p : j.priorCell o a ⟨y,u⟩) : splitBalance j.r j.h t ⟨y,u⟩ 0 :=
      r.laterConsult ac base (before.trans wu.le) (early.le.trans hi) p
        (fun m l h => prev y m l (h.trans_lt early))
    have act := j.physical _ _ _ hit
    exact r.prior_call initialLate hi stamp next lag wu.le un lim.le act now
      (prev x w before next.1 stamp) near

theorem laterBound (ac : a ≤ c) (base : laterInitial j o a b c t) (lo : c ≤ v) (hi : v ≤ b)
    (now : j.priorCell o a ⟨x,v⟩) : v ≤ t := by
  have paid := r.laterConsult ac base lo hi now (fun _ l h => r.laterCarry ac base l (h.trans hi))
  exact le_self_add.trans paid

end Stage.Intact
end
end Gacs.Paper.Frontier
