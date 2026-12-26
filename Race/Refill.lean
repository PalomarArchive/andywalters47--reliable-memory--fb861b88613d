module

public import Race.Shove

/-! §§17.2, 17.5, 21.3. What stands at the next place of a bidder after a blocking cell was erased. Within five periods
a cell is born that covers the place: at the place itself, or strictly further off than the erased one, and then it is
issued from the far side. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control Trio
open Ten (Input)
variable {g : Goal} {e : Round g} {w x y z : ℤ} {T a b d q t u v : Time} {r : Bool} {L : ℕ}

/-- The place next to z on the side away from r. -/
abbrev pitch (e : Round g) (z : ℤ) (r : Bool) : ℤ := Ten.shift z (!r) e.j.s.B

/-- A live donor stands at z during [a,b] and its request toward the empty side is up. -/
structure Asks (e : Round g) (z : ℤ) (r : Bool) (a b T : Time) : Prop where
  dyed : Dyed e z T
  cap : b ≤ T
  live : ∀ t ∈ Set.Icc a b, (e.j.data z t).kind.live
  up : ∀ t ∈ Set.Icc a b, Seventeen.settled ((e.j.data z t).req (!r))

theorem Asks.fill (A : Asks e z r a b T) (late : 2*e.j.s.high ≤ a) (span : a+5*e.j.s.high ≤ b) :
    ∃ v ∈ Set.Icc a (a+5*e.j.s.high), ∃ x, Seventeen.site (pitch e z r) e.j.s.B (!r) x ∧ e.j.present x v := by
  have B := unitB e
  have back : Ten.shift (pitch e z r) (!!r) e.j.M.B = z := by
    change Ten.shift (Ten.shift z (!r) e.j.M.B) (!!r) e.j.M.B = z
    cases r <;> simp [Ten.shift]
  have closeP : |pitch e z r - z| ≤ 2*(e.j.s.B:ℤ) := by rw [abs_le]; cases r <;> simp [pitch,Ten.shift] <;> omega
  have guardAt {y : ℤ} (hy : |y-z| ≤ 6*(e.j.s.B:ℤ)) {t : Time} (ht : t ≤ b) : Fourteen.guard e.j.M e.j.h y t true :=
    dayGuard e.waiting.1 (A.dyed.nearby hy).inside ((((ht.trans A.cap).trans A.dyed.cap).trans e.time).trans le_self_add)
  have ab : a ≤ b := le_self_add.trans span
  have c : Ten.clear e.j.M.L e.j.M.B e.j.M.P.upper e.j.h (pitch e z r) a true :=
    guardAt (closeP.trans (by omega)) ab a le_rfl le_self_add
  have legal := e.j.ground.regular
  have on (t : Time) (ht : t ∈ Set.Icc a b) : e.j.present z t := ((installed g).present _ _).mpr (A.live t ht).1
  have seen (t : Time) (ht : t ∈ Set.Icc a b) : Fourteen.seenLetter e.j.M.L (e.j.h z t) :=
    ⟨on t ht,fun k => (A.live t ht).2 (((installed g).latent_iff _ _).mp k)⟩
  by_contra! fail
  have vac : ∀ q, a ≤ q → q ≤ a+5*e.j.s.high → ¬e.j.present (pitch e z r) q := fun q i k => fail q ⟨i,k⟩ _ (.inl rfl)
  apply e.j.ok.2 _ _ .noBirth (by simp) c
  refine ⟨late,fun _ f g => vac _ f g,?_,?_,fun y hy u bu ub => ?_⟩
  · refine ⟨!!r,?_⟩
    intro v bv k
    have day : v ∈ Set.Icc a b := ⟨bv,k.trans span⟩
    have pos := e.j.M.P.pos.trans_le e.j.M.P.ordered
    have clean := c.good (Ten.center_in e.j.M.width (pitch e z r) true)
      (show Ten.active e.j.M.P.upper a a from ⟨lt_add_of_pos_right _ (by positivity),le_self_add⟩)
    have cleanVac := e.j.fills.vacancy _ (vac a le_rfl le_self_add) clean
    rw [back]
    have := Fourteen.potential e.j.issuer.fields (!r) cleanVac e.j.issuer.occupied e.j.fills.rule (seen v day)
      ((e.j.issuer.agrees _ (!r)).trans (A.up v day).1)
    exact this
  · intro v i k u d₀ d₁ e₀
    have holds := on v ⟨i,k.trans span⟩
    rw [←back] at holds
    exact fail v ⟨i,k⟩ u (.inr (Seventeen.opposite legal holds e₀ d₀ d₁)) e₀
  · exact dayGuard e.waiting.1 ((A.dyed.nearby (closeP.trans (by omega))).around hy) ((((((ub.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (show (3:Time) ≤ 5 by norm_num) zero_le) _)).trans span).trans A.cap).trans A.dyed.cap).trans
      e.time).trans le_self_add) u le_rfl le_self_add

/-- A birth in the strip behind the next place is issued from the far side. -/
theorem strip_issued (D : Dyed e z T) (cap : t ≤ T) (strip : Seventeen.strip (pitch e z r) e.j.s.B (!r) x) (early : a < t)
    (late : e.j.s.high < t) (stay : ∀ s ∈ Set.Icc a t, e.j.present z s) (born : Ten.birth e.j.M.L e.j.h x t) :
    Seventeen.issued e.j.issuer e.j.h x t (!r) := by
  have B := unitB e
  have near' : |x-z| ≤ 6*(e.j.s.B:ℤ) := by
    rw [abs_le]; cases r <;> simp [Seventeen.strip,pitch,Ten.shift] at strip <;> omega
  have guardX := dayGuard e.waiting.1 (D.nearby near').inside (((cap.trans D.cap).trans e.time).trans le_self_add)
  have source := e.j.sourced_at late guardX born
  refine Seventeen.must_issue e.j.ground.regular strip early (fun s lo hi => ?_) source
  have back : Ten.shift (pitch e z r) (!!r) e.j.M.B = z := by
    change Ten.shift (Ten.shift z (!r) e.j.M.B) (!!r) e.j.M.B = z
    cases r <;> simp [Ten.shift]
  rw [back]; exact stay s ⟨lo,hi⟩

theorem recent (r : Bool) (late : e.j.s.high < d) (day : q < b) (endAt : b ≤ d+10*e.j.s.high)
    (checks : ∀ u, d ≤ u → u ≤ b → Fourteen.guard e.j.M e.j.h x u true)
    (on : e.j.present x q) (req : (e.j.issuer.fields (e.j.h x q)).creating r = true)
    (earliest : d ≤ u) (last : u ≤ q) : e.j.present x u := by
  by_contra empty
  obtain ⟨v,uv,vq,born,sw,life⟩ := Seventeen.last_birth e.j.ground.regular last empty on
  have old := earliest.trans_lt uv
  have w : Fourteen.IntervalChecks e.j.M e.j.h x v q :=
    ⟨e.j.ok.2,e.j.ground.regular.right,e.j.ground.regular.finite,life,
      fun _ l h => checks _ (old.le.trans l) (h.trans day.le)⟩
  have valid := Stage.late_valid (late.trans old) (w.checks _ le_rfl vq) born
  obtain ⟨k,p,test⟩ := valid
  obtain ⟨s,fresh,no⟩ := born.2
  have cool := (e.j.fills.start k _ (by rwa [left_unique p fresh]) born.1 test).2.2 r
  have pay := (Seventeen.born_debt e.j.issuer r w vq sw req cool).2
  exact day.not_ge (endAt.trans ((add_le_add old.le (shortCost e.j.s)).trans pay))

/-- The issuer of a birth at t stood before it for ten periods, with a request up at a late date. -/
theorem issuer_life (issued : Seventeen.issued e.j.issuer e.j.h x t (!r)) (at' : a < t) (late : e.j.s.high < d)
    (room : t ≤ d+10*e.j.s.high) (checks : ∀ u, d ≤ u → u ≤ t → Fourteen.guard e.j.M e.j.h (Ten.shift x (!r) e.j.s.B) u true) :
    ∃ q, a < q ∧ q < t ∧ (e.j.issuer.fields (e.j.h (Ten.shift x (!r) e.j.s.B) q)).creating r = true ∧
      ∀ u ∈ Set.Icc d t, e.j.present (Ten.shift x (!r) e.j.s.B) u := by
  obtain ⟨letter,⟨s,start,left⟩,on,iss⟩ := issued.2
  rw [Bool.not_not] at iss
  obtain ⟨q,lo,hi⟩ := exists_between (max_lt start at')
  have first : a < q := (le_max_right _ _).trans_lt lo
  have atLetter : e.j.h (Ten.shift x (!r) e.j.s.B) q = letter := left q ((le_max_left _ _).trans_lt lo) hi
  rw [←atLetter] at on iss
  refine ⟨q,first,hi,iss,?_⟩
  rintro v ⟨dv,vb⟩
  rcases le_or_gt v q with before|after
  · exact recent r late hi room checks on iss dv before
  rcases vb.eq_or_lt with rfl|last
  · exact Seventeen.coexists issued
  have eq : e.j.h (Ten.shift x (!r) e.j.s.B) v = letter := left v ((le_max_left _ _).trans_lt (lo.trans after)) last
  change e.j.M.L.present _
  exact (congrArg e.j.M.L.present (eq.trans atLetter.symm)).mpr on

/-- A cell w which had a live adjacent neighbour on side r up to date a asks for nothing there soon after a. -/
theorem no_reask (when : d+2*e.j.s.high = a) (at' : a ≤ q) (soon : q < d+10*e.j.s.high)
    (checks : ∀ u, d ≤ u → u ≤ q → Fourteen.guard e.j.M e.j.h w u true) (stand : ∀ u ∈ Set.Icc d q, e.j.present w u)
    (seen : ∀ u ∈ Set.Ico d a, e.j.M.L.fits (e.j.h w u) (e.j.h (Ten.shift w r e.j.s.B) u) ∧
      Fourteen.seenLetter e.j.M.L (e.j.h (Ten.shift w r e.j.s.B) u)) :
    (e.j.issuer.fields (e.j.h w q)).creating r ≠ true := by
  intro req
  have earlier : d+e.j.s.high ≤ a := by
    rw [←when]
    exact add_le_add_right (le_mul_of_one_le_left' (by norm_num)) _
  have da := le_self_add.trans earlier
  have o : Fourteen.IntervalChecks e.j.M e.j.h w d q :=
    ⟨e.j.ok.2,e.j.ground.regular.right,e.j.ground.regular.finite,fun u i k => stand u ⟨i,k⟩,checks⟩
  have on : Fourteen.up e.j.M e.j.h w a := fun _ i f =>
    o.occupied _ (le_of_add_le_add_right (earlier.trans f)) (i.trans at')
  have obs : Fourteen.observed e.j.M e.j.h w a := fun _ i f =>
    o.checks _ (le_of_add_le_add_right (earlier.trans f.le)) (i.trans at')
  obtain ⟨u,m,k,act⟩ := Fourteen.last_read o.passed o.regular o.finite on obs (le_add_self.trans earlier)
  have du : d ≤ u := le_of_add_le_add_right (when.le.trans k.le)
  have ua : u < a :=
    (lt_add_of_pos_right u (by have := e.j.M.P.pos; positivity : 0 < e.j.M.P.lower/4)).trans_le m
  have uq := ua.le.trans at'
  have near' := seen u ⟨du,ua⟩
  have yes := Seventeen.observesSide e.j.issuer (j:=r) (e.j.ground.regular.legal u)
    (o.checks _ du uq) (o.occupied _ du uq) near'.2 near'.1
  have sw := e.j.issuer.action _ _ _ (o.occupied _ du uq) (o.occupied _ da at') act r
  obtain ⟨v,va,vt,eq,hi⟩ := latest o.regular o.finite w a
  obtain ⟨t,ta,pre,stamp⟩ := Fourteen.last_switch o.passed on obs (le_add_self.trans earlier)
  have dv := (le_of_add_le_add_right (earlier.trans pre.le)).trans (hi _ ta stamp)
  have leg : Fourteen.IntervalChecks e.j.M e.j.h w v q :=
    ⟨o.passed,o.regular,o.finite,fun _ i j => o.occupied _ (dv.trans i) j,fun _ i j => o.checks _ (dv.trans i) j⟩
  have within : q < v+603*e.j.s.low :=
    soon.trans_le (add_le_add dv ((shortCost e.j.s).trans (mul_le_mul_of_nonneg_right (by norm_num) zero_le)))
  apply Seventeen.paid_lock e.j.issuer r leg (va.trans at') vt req within
  rw [←eq,sw]
  exact (Seventeen.guarded_bounds _ _ _ _).2.2 yes

/-- After a rested blocking cell y is gone, the cell x born within the next six periods in the strip is issued from the
far side, and lies strictly further off. -/
theorem displaced (D : Dyed e z T) (cap : t ≤ T) (stripY : Seventeen.strip (pitch e z r) e.j.s.B (!r) y)
    (stripX : Seventeen.strip (pitch e z r) e.j.s.B (!r) x) (rest : Press.rested e y u) (ut : u ≤ t) (tu : t ≤ u+6*e.j.s.high)
    (stay : ∀ s, u ≤ s+8*e.j.s.high → s ≤ t → e.j.present z s) (born : Ten.birth e.j.M.L e.j.h x t) :
    (if r then x < y else y < x) ∧
      ∃ q d, q < t ∧ d+2*e.j.s.high ≤ q ∧ t ≤ d+10*e.j.s.high ∧
        (e.j.issuer.fields (e.j.h (Ten.shift x (!r) e.j.s.B) q)).creating r = true ∧
        ∀ s ∈ Set.Icc d t, e.j.present (Ten.shift x (!r) e.j.s.B) s := by
  have B := unitB e
  have hp : 0 < e.j.s.high := by exact_mod_cast e.j.M.P.pos.trans_le e.j.M.P.ordered
  obtain ⟨c,cu,uc,germ⟩ := rest
  let d := c+4*e.j.s.high
  let a := c+6*e.j.s.high
  have da : d+2*e.j.s.high = a := by unfold d a; ring
  have at' : a < t := cu.trans_le ut
  have dla : d ≤ a := le_self_add.trans_eq da
  have room : t ≤ d+10*e.j.s.high := by
    refine (tu.trans (add_le_add_left uc _)).trans_eq ?_
    unfold d; ring
  have late : e.j.s.high < d := by
    have : 4*e.j.s.high ≤ d := le_add_self
    exact (lt_mul_of_one_lt_left hp (by norm_num)).trans_le this
  have ca : u ≤ a+8*e.j.s.high := uc.trans (add_le_add_left le_self_add _)
  have issued := strip_issued D cap stripX at' (late.trans (dla.trans_lt at'))
    (fun s hs => stay s (ca.trans (add_le_add_left hs.1 _)) hs.2) born
  have nearX : |Ten.shift x (!r) e.j.s.B-z| ≤ 6*(e.j.s.B:ℤ) := by
    rw [abs_le]; cases r <;> simp [Seventeen.strip,pitch,Ten.shift] at stripX ⊢ <;> omega
  have nearY : |y-z| ≤ 6*(e.j.s.B:ℤ) := by
    rw [abs_le]; cases r <;> simp [Seventeen.strip,pitch,Ten.shift] at stripY <;> omega
  have checks : ∀ v, d ≤ v → v ≤ t → Fourteen.guard e.j.M e.j.h (Ten.shift x (!r) e.j.s.B) v true := fun v _ hi =>
    dayGuard e.waiting.1 (D.nearby nearX).inside ((((hi.trans cap).trans D.cap).trans e.time).trans le_self_add)
  obtain ⟨q,aq,qt,req,stand⟩ := issuer_life issued at' late room checks
  have old (s : Time) (hs : s ∈ Set.Icc d a) : (e.j.data y s).kind = .germ := germ s ⟨le_self_add.trans hs.1,hs.2⟩
  have onY (s : Time) (hs : s ∈ Set.Icc d a) : e.j.present y s :=
    ((installed g).present _ _).mpr ((old s hs).trans_ne (by decide : Kind.germ ≠ .vac))
  refine ⟨?_,q,d,qt,da.le.trans aq.le,room,req,stand⟩
  have distinct : x ≠ y := by
    rintro rfl
    refine no_reask da aq.le (qt.trans_le room) (fun v lo hi => checks v lo (hi.trans qt.le))
      (fun s hs => stand s ⟨hs.1,hs.2.trans qt.le⟩) (fun s hs => ?_) req
    have back : Ten.shift (Ten.shift x (!r) e.j.s.B) r e.j.s.B = x := by cases r <;> simp [Ten.shift]
    rw [back]
    have hs' : s ∈ Set.Icc d a := ⟨hs.1,hs.2.le⟩
    have st := hs.2.le.trans at'.le
    exact ⟨D.fit nearX nearY (st.trans cap) (stand s ⟨hs.1,st⟩) (onY s hs'),onY s hs',fun k => by
      have := ((installed g).latent_iff _ _).mp k
      exact absurd ((old s hs').symm.trans this) (by decide)⟩
  have both : e.j.present y a := onY a ⟨dla,le_rfl⟩
  have there := stand a ⟨dla,at'.le⟩
  have k₀ := e.j.ground.regular.legal a _ _ both there
  have k₁ := e.j.ground.regular.legal a _ _ there both
  change _ → _ + (e.j.s.B:ℤ) ≤ _ at k₀ k₁
  cases r <;> simp [Seventeen.strip,pitch,Ten.shift] at stripX stripY k₀ k₁ ⊢ <;> omega

end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
