module

public import Chan.Clock

/-! **One step of a growth arm under the candidate law.** Beside a steady ready sender with a calm far side, the next base is
occupied within a fixed time: 2·growDelay + 1170 periods, whatever stands there at the start. No count of lost races is needed. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Chan
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Control Gap15
open Ten (Input Rob)
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {M : Rob S D} {z : Law s M} {h : History ℤ S} {x y : ℤ} {a b c e o v t : Time} {k : Bool}

/-- A served blocker is gone within growDelay + 269 periods. -/
theorem _root_.Gacs.Paper.SteadyBirth.Law.must_leaveC (r : IntervalChecks M h y b t) (sv : ∀ q, b ≤ q → q ≤ t → Served (z.look h y q) (!k)) :
    ¬b+((growDelay+269:ℕ):Time)*M.P.upper ≤ t := by
  intro long
  have act : acts M h y b t (fun v => debt (!k) (z.cell v).2) := by
    intro q w l u made
    have on := r.occupied q l u
    exact (z.writes on made).paysC (sv q l u) ((z.present _).mp on)
  have zero := ready r (N := growDelay+268) (fun v => debt_le _) act (by
    refine le_trans (le_of_eq ?_) long
    rw [tau]; push_cast; ring)
  have on := (z.present _).mp (r.occupied t (le_self_add.trans long) le_rfl)
  have a := left_le (z.cell (h y t)).2
  unfold debt at zero
  rw [ite_eq_right on] at zero
  split_ifs at zero <;> omega

/-- A sleeping dying blocker is gone within two periods. -/
theorem _root_.Gacs.Paper.SteadyBirth.Law.napC (r : IntervalChecks M h y o t) (sv : ∀ q, o ≤ q → q ≤ t → Served (z.look h y q) (!k)) (oe : o+M.P.upper ≤ e)
    (lat : (z.at' h y e).kind = .latent) (dy : (z.at' h y e).death.dying = true) : ¬e+2*M.P.upper ≤ t := by
  intro long
  have pos : 0 < M.P.upper := M.P.pos.trans_le M.P.ordered
  have eo : o ≤ e := le_self_add.trans oe
  have et : e ≤ t := le_self_add.trans long
  have pl : 0 < M.P.lower/4 := by have := M.P.pos; positivity
  have stay : ∀ q, e ≤ q → q ≤ t → (z.at' h y q).kind = .latent ∧ (z.at' h y q).death.dying = true := by
    by_contra! bad
    obtain ⟨q,l,u,off⟩ := bad
    obtain ⟨d,ed,dq,sw,_,before⟩ := firstExit r.regular r.finite
      (P := fun v => (z.cell v).2.kind = .latent ∧ (z.cell v).2.death.dying = true) l ⟨lat,dy⟩ (fun h => off h.1 h.2)
    obtain ⟨w,c,i,_⟩ := prior r.finite (zero_le.trans_lt ed) sw
    have dt := dq.trans u
    have good : (z.cell (h y w)).2.kind = .latent ∧ (z.cell (h y w)).2.death.dying = true := by
      rcases le_total e w with l'|l'
      · exact before w l' i.1
      · rw [←throughout r.regular i l' ed]; exact before e le_rfl ed
    have on : M.L.present (h y w) := (z.present _).mpr (by rw [good.1]; decide)
    obtain ⟨u',m,n,late,eq,made⟩ := observation r.passed r.regular r.finite c i on (r.checks d (eo.trans ed.le) dt)
    have u'd : u' ≤ d := le_self_add.trans n
    have ou : o ≤ u' := le_of_add_le_add_right (oe.trans (ed.trans late).le)
    have := (z.writes (eq ▸ on) made).leavesC (sv u' ou (u'd.trans dt))
      (by change (z.cell (h y u')).2.kind = _; rw [eq]; exact good.1)
      (by change (z.cell (h y u')).2.death.dying = _; rw [eq]; exact good.2)
    exact (z.present _).mp (r.occupied d (eo.trans ed.le) dt) this
  let m := e+2*M.P.upper
  have em : e+M.P.upper ≤ m := add_le_add_right (by rw [two_mul]; exact le_self_add) _
  have om : o+M.P.upper ≤ m := oe.trans (le_self_add.trans em)
  obtain ⟨u,n,l,made⟩ := last_read r.passed r.regular r.finite
    (show up M h y m from fun _ i f => r.occupied _ (le_of_add_le_add_right (om.trans f)) (i.trans long))
    (fun _ i f => r.checks _ (le_of_add_le_add_right (om.trans f.le)) (i.trans long)) (le_add_self.trans em)
  have eu : e ≤ u := (lt_of_add_lt_add_right l).le
  have um : u ≤ m := le_self_add.trans n
  have g := stay u eu (um.trans long)
  exact (z.present _).mp (r.occupied m (le_self_add.trans om) long)
    ((z.writes (r.occupied u (eo.trans eu) (um.trans long)) made).leavesC (sv u (eo.trans eu) (um.trans long)) g.1 g.2)

/-- **The claim shows.** Four periods after the sender began, the growth timer of a served blocker in sight is running. -/
theorem _root_.Gacs.Paper.SteadyBirth.Law.claim_showsC (r : IntervalChecks M h y b t) (sv : ∀ q, b ≤ q → q ≤ t → Served (z.look h y q) (!k))
    (lit : ∀ q, b ≤ q → q ≤ t → (z.at' h y q).kind.live) (long : b+4*M.P.upper ≤ t) : pressed' (z.at' h y t) (!k) := by
  let F : S → ℕ := fun v => if (z.cell v).2.kind.live then
    (if ((z.cell v).2.growWait (!k) false).val = 0 then 2 else if ((z.cell v).2.growWait (!k) false).val = growDelay then 1 else 0) else 0
  have big : 1 < growDelay := by decide
  have act : acts M h y b t F := by
    intro q w l u made
    have old := lit q l u
    by_cases new : (z.cell w).2.kind.live
    · have o := z.writes ((z.present _).mpr old.1) made
      have e : (z.cell w).2.growWait (!k) false = growTick (z.look h y q) (!k) false := by rw [o.grow new.1 (.inr old)]
      have old' : (z.cell (h y q)).2.kind.live := old
      have lt := ((z.cell (h y q)).2.growWait (!k) false).isLt
      change F w = 0 ∨ F w < F (h y q)
      dsimp only [F]
      rw [ite_eq_left new,ite_eq_left old',e]
      by_cases one : ((z.look h y q).center.2.growWait (!k) false).val = 1
      · left
        have due : dueExt (z.look h y q) (!k) false ∧ (z.look h y q).center.2.kind.live := ⟨⟨(sv q l u).asked,one⟩,old⟩
        rw [growTick,ite_eq_left due]
        rw [one,ite_eq_right (by decide),ite_eq_right big.ne]
      · have no : ¬(dueExt (z.look h y q) (!k) false ∧ (z.look h y q).center.2.kind.live) := fun h => one h.1.2
        rw [growTick,ite_eq_right no,decide_eq_true (sv q l u).asked]
        change _ ∨ _ < (if ((z.look h y q).center.2.growWait (!k) false).val = 0 then 2 else
          if ((z.look h y q).center.2.growWait (!k) false).val = growDelay then 1 else 0)
        have lt' : ((z.look h y q).center.2.growWait (!k) false).val < growDelay+1 := lt
        generalize (z.look h y q).center.2.growWait (!k) false = c at one lt' ⊢
        by_cases c₀ : c.val = 0
        · right
          have e : (waitStep true c).2.val = growDelay := by simp [waitStep,c₀,loaded]
          rw [e,ite_eq_left c₀,ite_eq_right (by omega),ite_eq_left rfl]
          exact Nat.one_lt_two
        · left
          have e : (waitStep true c).2.val = c.val-1 := by simp [waitStep,c₀,one]
          rw [e,ite_eq_right (by omega),ite_eq_right (by omega)]
    · left
      exact ite_eq_right new
  have F₂ : ∀ v, F v ≤ 2 := fun v => by dsimp only [F]; split_ifs <;> omega
  have zero : F (h y t) = 0 := ready r (N := 3) (fun v => (F₂ v).trans (by decide)) act (by
    refine le_trans (add_le_add_right (le_of_eq ?_) _) long
    rw [tau]; push_cast; ring)
  have live : (z.cell (h y t)).2.kind.live := lit t (le_self_add.trans long) le_rfl
  intro bad
  have v : ((z.cell (h y t)).2.growWait (!k) false).val = growDelay := congrArg Fin.val bad
  dsimp only [F] at zero
  rw [ite_eq_left live,v,ite_eq_right (by omega),ite_eq_left rfl] at zero
  exact absurd zero (by decide)

end
end Gacs.Paper.SteadyBirth.Chan
