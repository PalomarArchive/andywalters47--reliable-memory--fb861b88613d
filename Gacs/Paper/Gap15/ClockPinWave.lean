module

public import Gacs.Paper.Gap15.ClockPinCall

/-! G · §16.4 → §20.2. By induction on the height of a directed pulse, even on a split row, all signed freeze records in the body thaw within the fixed delay. The end conditions are proved by the active ports alone. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {side : Bool}

/-- The same level step from the actual calls, with no bond assumed on the marker side. -/
theorem fade_from {x : ℤ} {r : Bool} (life : MemberRun j.A x a b) (age : a+j.pinStep n ≤ b)
    (calm : ∀ t ∈ Set.Icc a b, ¬exposed (rows (Control.pulseRead (j.inputAt x t))) r)
    (source : ∀ t ∈ Set.Icc a b, paired (rows (Control.pulseRead (j.inputAt x t))) r →
      ¬shortPin r n ((Control.pulseRead (j.inputAt x t)).side r).frozen)
    (self : ∀ t ∈ Set.Icc a b, ¬shortPin r n (j.A.F (j.h x t)).frozen)
    (firm : n+1 < Twelve.reach ∨ ∀ u ∈ Set.Icc a b, Control.lackSide (j.takenAt x u) ≠ some r) :
    ¬shortPin r (n+1) (j.A.F (j.h x b)).frozen := by
  by_cases low : n < delta
  · rw [pinStep,ite_eq_left low] at age
    let debt (v : j.L.S) := pinDebt r (n+1) (Seventeen.stored (j.cell v).2)
    apply (pin_bounds r (n+1) (Seventeen.stored (j.cell (j.h x b)).2)).1.mp
    refine Fourteen.ready life.run (work := debt)
      (fun _ => (pin_bounds _ _ _).2) ?_ age
    intro u z au ub step
    have follow := j.physical (atTime j.h u) x _ step
    have law := full_pulse follow (life.live u ⟨au,ub⟩)
    unfold debt
    rw [law,propped_debt (.inl (by change n < 21 at low; change n+1 < 63; omega))]
    exact quiet_pulse (b:=r) (n:=n) _ _ (calm u ⟨au,ub⟩) (source u ⟨au,ub⟩)
  rw [pinStep,ite_eq_right low] at age
  let left (v : j.L.S) : ℕ := if shortPin r (n+1) (Seventeen.stored (j.cell v).2).pin then 1 else 0
  have done : left (j.h x b) = 0 := by
    refine Fourteen.ready life.run (work := left) (N:=1)
      (fun _ => by unfold left; split <;> omega) ?_ age
    intro u z au ub step
    have follow := j.physical (atTime j.h u) x _ step
    have law := full_pulse follow (life.live u ⟨au,ub⟩)
    left
    unfold left
    rw [law]
    apply ite_eq_right
    refine mt (propped_short (firm.imp_right fun g => g u ⟨au,ub⟩)).mp ?_
    exact (far_call _ _ (not_lt.mp low) (calm u ⟨au,ub⟩) (source u ⟨au,ub⟩) (self u ⟨au,ub⟩))
  intro bad
  have one : left (j.h x b) = 1 := ite_eq_left bad
  omega

/-- Every member of a full colony counts its complete support on both sides after 86 dwells. -/
theorem row_firm {k : ℕ} {t : Time} {r : Bool} (safe : j.pitchGuard o a b)
    (whole : ∀ t ∈ Set.Icc a b, Nineteen.cohort j.r j.h o t) (on : k < j.s.Q)
    (late : a+86*j.M.P.upper ≤ t) (hi : t ≤ b) :
    Control.lackSide (j.takenAt (Nineteen.place j.s o k) t) ≠ some r := by
  have ab : a ≤ b := le_self_add.trans (late.trans hi)
  have back : j.Backed (fun _ y => ∃ k < j.s.Q, y = Nineteen.place j.s o k) r a b := by
    rintro m y ⟨k,on,rfl⟩
    refine ⟨⟨j.ground,ab,fun t q => ((whole t q).2 k on).2,fun t q => safe k on t q⟩,
      fun u hu => ?_⟩
    have idx : index (j.A.F (j.h (Nineteen.place j.s o k) u)).toHead = (k:ℤ) :=
      (whole u hu).1.2 k on
    have port := j.cohort_port on (whole u hu) r
    cases r
    · cases k with
      | zero => exact .inl idx
      | succ k => exact port.imp_right fun g =>
          ⟨g.2.1,g.1,k,Nat.lt_of_succ_lt on,(j.pitch_next o k).2⟩
    by_cases last : k+1 < j.s.Q
    · exact port.imp_right fun g => ⟨g.2.1,g.1,k+1,last,(j.pitch_next o k).1⟩
    left
    change index (j.A.F (j.h (Nineteen.place j.s o k) u)).toHead = (j.s.Q:ℤ)-1
    rw [idx]
    omega
  exact back.enough ⟨k,on,rfl⟩ late hi

/-- Include the observation lag at every height. Inputs in
the two exterior arms are required to be free of old pins,
but no control flags inside the row are prescribed. -/
theorem row_pins (safe : j.pitchGuard o a b)
    (whole : ∀ t ∈ Set.Icc a b, Nineteen.cohort j.r j.h o t)
    (ends : ∀ x t, t ∈ Set.Icc a b → resident j.r j.h o ⟨x,t⟩ →
      (headAt j.r j.h ⟨x,t⟩).kind ≠ .member → (headAt j.r j.h ⟨x,t⟩).frozen.val = 0)
    (due : j.pinTime a n ≤ v) (hi : v ≤ b) (here : resident j.r j.h o ⟨x,v⟩) :
    ¬shortPin side n (headAt j.r j.h ⟨x,v⟩).frozen := by
  induction n generalizing v x with
  | zero => exact no_short _ _
  | succ n ih =>
    rw [next_pinTime] at due
    have av : a ≤ j.pinTime a n := le_self_add
    have iv : j.pinTime a n ≤ v := le_self_add.trans due
    by_cases mem : (headAt j.r j.h ⟨x,v⟩).kind = .member
    · obtain ⟨k,on,rfl⟩ := j.in_pitch here mem
      let y := Nineteen.place j.s o k
      have run : MemberRun j.A y (j.pinTime a n) v :=
        ⟨j.ground,iv,
          fun t q => ((whole t ⟨av.trans q.1,q.2.trans hi⟩).2 k on).2,
          fun t q => safe k on t ⟨av.trans q.1,q.2.trans hi⟩⟩
      refine j.fade_from (r:=side) (n:=n) run due (fun t g => ?_) (fun t g => ?_) (fun t g => ?_)
        (firm := by
          by_cases low : n+1 < Twelve.reach
          · exact .inl low
          have wide : 62 ≤ n := by change ¬n+1 < 63 at low; omega
          exact .inr fun u g => j.row_firm safe whole on
            ((j.pinTime_wide a wide).trans g.1) (g.2.trans hi))
      all_goals
        obtain ⟨l,h⟩ := g
        have q : t ∈ Set.Icc a b := ⟨av.trans l,h.trans hi⟩
      · exact j.row_quiet (side:=side) (whole _ q) on (safe _ on _ q)
      · exact j.pin_source (n:=n) (side:=side) (whole _ q) on
          (fun _ r => ih l q.2 r)
      exact ih l q.2 (j.cohort_resident (whole _ q) on)
    have off := ends _ _ ⟨av.trans iv,hi⟩ here mem
    intro p
    have sign := p.1
    cases side <;> simp [points,off] at sign

end Stage

end
end Gacs.Paper.Frontier
