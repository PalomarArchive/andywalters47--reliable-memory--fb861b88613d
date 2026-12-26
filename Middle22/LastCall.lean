module

public import Middle22.Call
public import Mine.TracesPass
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! Column facts behind the toll. The load of a member stays as it is for the whole window after a call that saw it
open. A member that is lost marked, with less than the full load, saw a higher load at a covered call at most 531
dwells before. A donor that carries a load is marked by its own child and stays marked. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x y : ℤ} {a b c i o r s t u v w z : Time} {dir : Bool}

theorem release_long : 3200000 ≤ Control.releaseDelay := by
  unfold Control.releaseDelay; decide

/-- A call that sees the member open or beside a higher load loads the release timer and keeps the load. -/
theorem call_loads (made : producedAt j.A x o r) (old : (j.A.F (j.A.h x o)).kind.live)
    (new : (j.A.F (j.A.h x r)).kind.live)
    (see : anyExposed (readAt j.fields x o) ∨ Fourteen.higher (readAt j.fields x o)) :
    (j.fields.repair (j.h x r)).healing = (j.fields.repair (j.h x o)).healing ∧
      j.clearClock.wait (j.h x r) = loaded Control.releaseDelay := by
  obtain ⟨_,_,real,q⟩ := j.clearClock.update _ _ made (by rw [j.fields.actor]; exact old)
    (by rw [j.fields.actor]; exact new)
  rw [real ⟨atTime j.h o,x,rfl⟩] at q
  have off : decide (¬anyExposed (readAt j.fields x o) ∧ ¬Fourteen.higher (readAt j.fields x o)) = false :=
    decide_eq_false fun g => see.elim g.1 g.2
  have h₁ := congrArg (fun z => z.1) q
  have h₂ := congrArg (fun z => z.2.2.2) q
  change (clearStep (readAt j.fields x o) (j.fields.delay (j.h x o)) (j.clearClock.wait (j.h x o))).1 =
    (j.fields.repair (j.h x r)).healing at h₁
  change (clearStep (readAt j.fields x o) (j.fields.delay (j.h x o)) (j.clearClock.wait (j.h x o))).2.2.2 =
    j.clearClock.wait (j.h x r) at h₂
  simp only [clearStep,off,waitStep,Bool.not_false,Bool.true_or,ite_true,Bool.false_eq_true,ite_false] at h₁ h₂
  exact ⟨h₁.symm,h₂.symm⟩

/-- With a loaded release timer the load stays for 3,090,000 dwells. -/
theorem load_keeps (run : MemberRun j.A x u t) (full : j.clearClock.wait (j.h x u) = loaded Control.releaseDelay)
    (short : t ≤ u+((3090000:ℕ):Time)*j.s.high) :
    (j.fields.repair (j.h x t)).healing = (j.fields.repair (j.h x u)).healing := by
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite x x run.first
  have ticks : g.n ≤ 3097690 := j.grid_long run g short
  have big := release_long
  have all (i : ℕ) (h : i ≤ g.n) :
      (j.fields.repair (j.h x (g.date i))).healing = (j.fields.repair (j.h x u)).healing ∧
        Control.releaseDelay ≤ (j.clearClock.wait (j.h x (g.date i))).val+i := by
    induction i with
    | zero => rw [g.first,full]; exact ⟨rfl,le_rfl⟩
    | succ i ih =>
      have prev := Nat.le_of_succ_le h
      obtain ⟨o,l⟩ := ih prev
      by_cases eq : j.h x (g.date (i+1)) = j.h x (g.date i)
      · rw [eq]; exact ⟨o,by omega⟩
      obtain ⟨w,hit,agree⟩ := PairGrid.active (A:=j.A) g run h eq
      have live := run.active ⟨(g.point prev).1,(g.point prev).2.1⟩
      change j.h x w = j.h x (g.date i) at agree
      change (j.A.F (j.h x (g.date i))).kind.live at live
      rw [←agree] at live o l
      obtain ⟨e₁,e₂⟩ := j.clearClock.step ⟨_,rfl,hit.called⟩ live
        (run.active ⟨(g.point h).1,(g.point h).2.1⟩) (by
          change 1 < (j.clearClock.wait (j.h x w)).val; omega)
      exact ⟨e₁.trans o,by
        change (j.clearClock.wait (j.h x w)).val ≤ (j.clearClock.wait (j.h x (g.date (i+1)))).val+1 at e₂
        omega⟩
  have := (all g.n le_rfl).1
  rwa [g.last] at this

/-- An unopened stretch of two dwells still contains a physical call. -/
theorem still_call (run : MemberRun j.A x c b) (long : c+2*j.s.high ≤ b) (none : ∀ w ∈ Set.Ioc c b, ¬switch j.A.h x w) :
    ∃ i r, PhysicalRead j.A x i r ∧ r ∈ Set.Ioc c b ∧ j.A.h x i = j.A.h x c ∧ j.A.h x r = j.A.h x c := by
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have flat (w) (cw : c ≤ w) (wb : w ≤ b) : j.A.h x w = j.A.h x c := by
    by_contra ne
    obtain ⟨k,ck,kw,sw,-,-⟩ := firstExit (x:=x) (P:=fun z => z = j.A.h x c) j.ground.regular.right
      j.ground.regular.finite cw rfl ne
    exact none k ⟨ck,kw.trans wb⟩ sw
  obtain ⟨i,ci,ib,-,made⟩ := run.latest long
  have ib' : i < i+j.s.high/2 := lt_add_of_pos_right _ (div_pos pos (by norm_num))
  have cr : c < min b (i+j.s.high/2) := lt_min (ci.trans_lt ib) (ci.trans_lt ib')
  have rb : min b (i+j.s.high/2) ≤ b := min_le_left _ _
  refine ⟨i,min b (i+j.s.high/2),⟨lt_min ib ib',?_,?_,?_,?_⟩,⟨cr,rb⟩,flat i ci ib.le,flat _ cr.le rb⟩
  · exact (min_le_right _ _).trans_lt (add_lt_add_right (NNReal.half_lt_self pos.ne') i)
  · unfold producedAt at made ⊢
    rw [flat _ cr.le rb,←flat b (ci.trans ib.le) le_rfl]
    exact made
  · intro w iw wr
    rw [flat w (ci.trans iw) (wr.le.trans rb),flat i ci ib.le]
  intro w iw wr
  exact none w ⟨ci.trans_lt iw,wr.le.trans rb⟩

/-- When every call spends the die timer, it falls by one in two dwells. -/
theorem die_falls (run : MemberRun j.A x a t)
    (spend : ∀ o r, PhysicalRead j.A x o r → r ∈ Set.Ioc a t → j.dieLeft x r < j.dieLeft x o) (k : ℕ) :
    ∀ {b}, b ≤ t → a+(k:Time)*(2*j.s.high) ≤ b → j.dieLeft x b+k ≤ j.dieLeft x a := by
  have down {c b} (ac : a ≤ c) (cb : c ≤ b) (bt : b ≤ t) : j.dieLeft x b ≤ j.dieLeft x c := by
    have part := run.during ac cb bt
    obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite x x cb
    have all (i : ℕ) (h : i ≤ g.n) : j.dieLeft x (g.date i) ≤ j.dieLeft x c := by
      induction i with
      | zero => rw [g.first]
      | succ i ih =>
        have prev := Nat.le_of_succ_le h
        have o := ih prev
        by_cases eq : j.h x (g.date (i+1)) = j.h x (g.date i)
        · have same : j.dieLeft x (g.date (i+1)) = j.dieLeft x (g.date i) := by
            unfold dieLeft; rw [show j.A.h x (g.date (i+1)) = j.A.h x (g.date i) from eq]
          rwa [same]
        obtain ⟨w,hit,agree⟩ := PairGrid.active (A:=j.A) g part h eq
        have drop := spend w _ hit ⟨ac.trans_lt (g.first.symm.trans_lt (g.strict 0 (i+1) (Nat.succ_pos i) h)),
          (g.point h).2.1.trans bt⟩
        have same : j.dieLeft x w = j.dieLeft x (g.date i) := by
          unfold dieLeft; rw [agree]
        omega
    have := all g.n le_rfl
    rwa [g.last] at this
  induction k with
  | zero => intro b bt ab; simpa using down le_rfl (by simpa using ab) bt
  | succ k ih =>
    intro b bt long
    let c : Time := a+(k:Time)*(2*j.s.high)
    have cb : c+2*j.s.high ≤ b := by
      refine le_trans (le_of_eq ?_) long
      simp only [c]; push_cast; ring
    have ac : a ≤ c := le_self_add
    have cb' : c ≤ b := le_self_add.trans cb
    have before := ih (b:=c) (cb'.trans bt) le_rfl
    suffices j.dieLeft x b < j.dieLeft x c by omega
    by_cases still : ∀ w ∈ Set.Ioc c b, ¬switch j.A.h x w
    · obtain ⟨i,r,hit,hr,e₁,e₂⟩ := still_call (run.during ac cb' bt) cb still
      have := spend i r hit ⟨ac.trans_lt hr.1,hr.2.trans bt⟩
      unfold dieLeft at this
      rw [e₁,e₂] at this
      omega
    push Not at still
    obtain ⟨w,hw,sw⟩ := still
    have aw := ac.trans_lt hw.1
    have wt := hw.2.trans bt
    obtain ⟨u,hit,-⟩ := outgoing aw (run.tests w ⟨aw.le,wt⟩) sw
      (fun y h => run.live y ⟨h.1,h.2.le.trans wt⟩)
    have drop := spend u w hit ⟨aw,wt⟩
    have top := max_lt hw.1 hit.before
    have same : j.dieLeft x (max c u) = j.dieLeft x u := by
      unfold dieLeft; rw [hit.held _ (le_max_right _ _) top]
    have h₁ := down (c:=c) (b:=max c u) ac (le_max_left _ _) (top.le.trans wt)
    have h₂ := down (c:=w) (b:=b) aw.le hw.2 bt
    omega

theorem die_cap : j.dieLeft x t ≤ 265 :=
  (Fourteen.range (j.cell (j.A.h x t)).2.death (by decide)).2

/-- A call that finds a marked member open spends one unit of the die timer. -/
theorem open_spends (hit : PhysicalRead j.A x o r) (test : guard j.M j.A.h x o true)
    (old : member j.A x o) (new : member j.A x r) (hot : (j.fields.repair (j.h x o)).decaying = true)
    (ex : anyExposed (readAt j.fields x o)) : j.dieLeft x r < j.dieLeft x o := by
  obtain ⟨side,ex⟩ := ex
  have m : (j.A.F (j.A.h x o)).kind = .member := old
  have alive : (j.A.F (j.A.h x o)).kind.live := by rw [m]; trivial
  have alive' : (j.A.F (j.A.h x r)).kind.live := by rw [show (j.A.F (j.A.h x r)).kind = .member from new]; trivial
  obtain ⟨un,inner⟩ := (member_exposed _ _ m).mp ex
  have inner' : ¬endCell side (j.markAt x o).toHead := inner
  have := Fourteen.drops _ (by decide) ((j.physical (atTime j.A.h o) x _ hit.called).countdown alive alive'
    (.inr (.inr (.inr (.inl ⟨hot,side,alive,?_,?_⟩)))))
  · change Fourteen.left (j.cell (j.A.h x r)).2.death < Fourteen.left (j.cell (j.A.h x o)).2.death
    change Fourteen.left (j.cell (j.A.h x o)).2.death = Fourteen.left (j.cell (j.A.h x r)).2.death+1 at this
    omega
  · intro q
    have adj := q.1
    have sib := q.2
    change (view j.A.M.L j.A.F j.A.M.B (atTime j.A.h o) x).adjacent side at adj
    have eq := (location j.A.M.L j.A.F adj).2.2
    change siblings (j.A.F (j.A.h x o)).toCell
      ((view j.A.M.L j.A.F j.A.M.B (atTime j.A.h o) x).side side).toCell side at sib
    rw [eq] at sib
    exact un (link_port test sib).1
  intro cov
  rcases cov with c|c|c|c
  · exact inner' c.2
  · have q := c.1
    change (j.A.F (j.A.h x o)).kind.extension side at q
    rw [m] at q
    simp [Kind.extension] at q
  · obtain ⟨⟨k,q⟩,_⟩ := c
    exact Kind.noConfusion (m.symm.trans q)
  exact Kind.noConfusion (m.symm.trans c.1)

/-- A member lost marked, below the full load, saw a higher load at a covered call at most 531 dwells before. -/
theorem last_mark (run : MemberRun j.A x a t) (short : t ≤ a+((3090000:ℕ):Time)*j.s.high)
    (timer : j.fields.delay (j.h x a) = loaded markDelay)
    (load : ∀ w ∈ Set.Icc a t, (j.fields.repair (j.h x w)).healing.val < healSpan)
    (dry : ∀ w ∈ Set.Icc a t, ¬((j.fields.repair (j.h x w)).doomed = true ∧
      j.s.U-2*j.s.Q < (j.fields.repair (j.h x w)).age.val))
    (cold : (j.fields.repair (j.h x a)).decaying = false) (hot : (j.fields.repair (j.h x t)).decaying = true)
    (some : 0 < j.dieLeft x t) (new : switch j.A.h x a) :
    ∃ o r, PhysicalRead j.A x o r ∧ a ≤ o ∧ r ≤ t ∧ t ≤ o+531*j.s.high ∧ ¬anyExposed (readAt j.fields x o) ∧
      Fourteen.higher (readAt j.fields x o) := by
  by_contra! none
  have after {o r} (hit : PhysicalRead j.A x o r) (ar : a < r) : a ≤ o := by
    by_contra! early
    exact hit.stable a early ar new
  have near₀ {o r z : Time} (hit : PhysicalRead j.A x o r) (zr : z < r) (zt : t ≤ z+530*j.s.high) :
      t ≤ o+531*j.s.high := by
    refine zt.trans ((add_le_add_left (zr.trans hit.short).le _).trans (le_of_eq ?_))
    change o+j.s.high+530*j.s.high = _; ring
  have seek {z} (az : a ≤ z) (zt : z ≤ t) (c : (j.fields.repair (j.h x z)).decaying = false)
      (late : t ≤ z+530*j.s.high) : False := by
    obtain ⟨o,r,hit,date,shut,see⟩ := mark_cause55 run az zt short timer (fun w h => load w ⟨az.trans h.1,h.2⟩)
      (fun w h => dry w ⟨az.trans h.1,h.2⟩) c hot
    exact none o r hit (after hit (az.trans_lt date.1)) date.2 (near₀ hit date.1 late) shut see.higher
  by_cases long : a+530*j.s.high ≤ t
  swap
  · exact seek le_rfl run.first cold (not_le.mp long).le
  obtain ⟨e,he⟩ := exists_add_of_le long
  have eq : a+e+530*j.s.high = t := by rw [he]; ring
  have az : a ≤ a+e := le_self_add
  have zt : a+e ≤ t := eq ▸ le_self_add
  have far {i} (zi : a+e ≤ i) : t ≤ i+530*j.s.high := eq ▸ add_le_add_left zi _
  have marked (i) (zi : a+e ≤ i) (it : i ≤ t) : (j.fields.repair (j.h x i)).decaying = true := by
    by_contra no
    exact seek (az.trans zi) it (Bool.eq_false_iff.mpr no) (far zi)
  have := die_falls (run.during az zt le_rfl) (fun o r hit date => ?_) 265 le_rfl (by
    rw [←eq]; push_cast; exact le_of_eq (by ring))
  · have cap := die_cap (j:=j) (x:=x) (t:=a+e)
    omega
  have ar := az.trans_lt date.1
  have ao := after hit ar
  have ot := hit.before.le.trans date.2
  have m := run.live o ⟨ao,ot⟩
  have m' := run.live r ⟨ar.le,date.2⟩
  have open' : anyExposed (readAt j.fields x o) := by
    by_contra shut
    have low := none o r hit ao date.2 (near₀ hit date.1 eq.ge) shut
    obtain ⟨_,_,real,q⟩ := j.clearClock.update _ _ hit.called
      (by rw [j.fields.actor]; exact run.active ⟨ao,ot⟩)
      (by rw [j.fields.actor]; exact run.active ⟨ar.le,date.2⟩)
    rw [real ⟨atTime j.h o,x,rfl⟩] at q
    have write := congrArg (fun z => z.2.1) q
    change (repairControl (readAt j.fields x o) (j.fields.delay (j.h x o))).2.1 =
      (j.fields.repair (j.h x r)).decaying at write
    rw [clear_mark _ _ shut low,marked r date.1.le date.2] at write
    exact Bool.noConfusion write
  refine open_spends hit (run.tests o ⟨ao,ot⟩) m m' ?_ open'
  -- the state at the call is that of a date in the stretch
  have top := max_lt date.1 hit.before
  have := marked (max (a+e) o) (le_max_left _ _) (top.le.trans date.2)
  rwa [show j.h x (max (a+e) o) = j.h x o from hit.held _ (le_max_right _ _) top] at this

/-- A covered member with a load of its own beside a higher load behind the link in direction dir, whose holder was awake for the first two
dwells, is marked from then on, as long as it stays linked so or open in that direction. -/
theorem kept_mark (f : funded j.s) (run : MemberRun j.A y a t) (long : a+3*j.s.high ≤ z) (zt : z ≤ t)
    (meet : ∀ w ∈ Set.Ico a z, ∀ side, j.contact y side w)
    (inner : ¬endCell dir (j.markAt y t).toHead)
    (more : ∀ w ∈ Set.Ico a z, (j.fields.repair (j.h y w)).healing.val <
      (j.fields.repair (j.h (near j.A y dir) w)).healing.val)
    (positive : ∀ w ∈ Set.Ico a (a+2*j.s.high), 0 < (j.fields.repair (j.h y w)).healing.val)
    (awake : ∀ w ∈ Set.Ico a (a+2*j.s.high), (j.fields.repair (j.h (near j.A y dir) w)).dying.self = false)
    (gone : ∀ w ∈ Set.Icc z t, ¬j.contact y dir w) : (j.fields.repair (j.h y t)).decaying = true := by
  have two : a+2*j.s.high ≤ z := (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans long
  have ends (w) (h : w ∈ Set.Icc a t) : ¬endCell dir (j.markAt y w).toHead := by
    unfold endCell index at inner ⊢
    rw [j.stored f run h.1 h.2,←j.stored f run run.first le_rfl]
    exact inner
  have hot := higher_marks (run.during le_rfl le_self_add (two.trans zt)) le_rfl
    (fun w h => meet w ⟨h.1,h.2.trans_le two⟩) (fun w h => ends w ⟨h.1,h.2.trans (two.trans zt)⟩)
    (fun w h => more w ⟨h.1,h.2.trans_le two⟩) positive awake
  refine mark_keeps (run.during le_self_add (two.trans zt) le_rfl) (fun w r hit date => ?_) hot
  have aw : a ≤ w := by
    have h : a+j.s.high+j.s.high < w+j.s.high := by
      rw [add_assoc,←two_mul]
      exact date.1.trans hit.short
    exact le_self_add.trans (lt_of_add_lt_add_right h).le
  have wt : w ≤ t := hit.before.le.trans date.2
  rcases lt_or_ge w z with pre|post
  · exact .inr (linked_higher (run.tests w ⟨aw,wt⟩) (meet w ⟨aw,pre⟩ dir) (ends w ⟨aw,wt⟩) (more w ⟨aw,pre⟩))
  have m : (j.A.F (j.A.h y w)).kind = .member := run.live w ⟨aw,wt⟩
  exact .inl ⟨dir,(member_exposed _ _ m).mpr ⟨fun q => gone w ⟨post,wt⟩ (read_link q),ends w ⟨aw,wt⟩⟩⟩

/-- So it is lost before 267 dwells after the link went. -/
theorem kept_falls (f : funded j.s) (run : MemberRun j.A y a t) (long : a+3*j.s.high ≤ z)
    (meet : ∀ w ∈ Set.Ico a z, ∀ side, j.contact y side w)
    (inner : ¬endCell dir (j.markAt y t).toHead)
    (more : ∀ w ∈ Set.Ico a z, (j.fields.repair (j.h y w)).healing.val <
      (j.fields.repair (j.h (near j.A y dir) w)).healing.val)
    (positive : ∀ w ∈ Set.Ico a (a+2*j.s.high), 0 < (j.fields.repair (j.h y w)).healing.val)
    (awake : ∀ w ∈ Set.Ico a (a+2*j.s.high), (j.fields.repair (j.h (near j.A y dir) w)).dying.self = false)
    (gone : ∀ w ∈ Set.Icc z t, ¬j.contact y dir w) : t < z+267*j.s.high := by
  have az : a ≤ z := le_self_add.trans long
  have total : z+j.s.high+266*j.s.high = z+267*j.s.high := by ring
  rcases lt_or_ge t (z+j.s.high) with soon|late
  · exact soon.trans_le (total ▸ le_self_add)
  have inner' : ¬endCell dir (j.markAt y (z+j.s.high)).toHead := by
    unfold endCell index at inner ⊢
    rw [j.stored f run (az.trans le_self_add) late,←j.stored f run run.first le_rfl]
    exact inner
  have hot := kept_mark f (run.during le_rfl (az.trans le_self_add) late) long le_self_add meet inner' more positive awake
    (fun w h => gone w ⟨h.1,h.2.trans late⟩)
  exact total ▸ marked_falls f run az le_rfl late inner gone hot
end
end Gacs.Paper.Frontier.Stage
#print axioms Gacs.Paper.Frontier.Stage.kept_falls
