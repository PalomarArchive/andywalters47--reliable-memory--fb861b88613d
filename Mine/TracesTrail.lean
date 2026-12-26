module

public import Mine.TracesPair
public import Mine.TracesClear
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

/-! One link of a trail inside the band. A vertex counts as a member when it is one or was one just before.
Then so does the next vertex, and the two ages, read less than a dwell before, are at most one step apart. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fifteen Nineteen Twenty Seventeen
open LipCount
open Fourteen hiding potential height
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x y : ℤ} {E s t u w : Time} {a c : (floorAt p.qread.levels j.n).S}

theorem step_in (pos : 0 < t) (ck : guard j.M j.h x t true)
    (occ : (j.A.F a).kind ≠ .vac) (left : leftValue j.h x t a) (ne : j.h x t ≠ a) :
    ∃ i : Ten.Input (Control.S j.s), i.center.2 = (j.cell a).2 ∧ Control.Follows i (j.data x t) := by
  have reg : Regular j.M.L.vacancy j.M.B j.h := j.ground.regular
  obtain ⟨c,stamp,cb,_⟩ := prior reg.finite pos (.inr ⟨a,left,ne⟩)
  have same : j.h x c = a :=
    left_unique ⟨c,cb.1,fun _ i e => throughout reg.right cb i.le e⟩ left
  obtain ⟨u,cu,eq,call⟩ := call_of cb stamp (by
    change (j.A.F (j.h x c)).kind ≠ _; rwa [same]) ck
  refine ⟨_,?_,call.act⟩
  change (j.cell (j.h x u)).2 = _
  rw [eq,same]

/-- A member just before, and live now: still a member. -/
theorem member_on (Et : E < t) (ck : guard j.M j.h x t true)
    (left : leftValue j.h x t a) (mem : (j.A.F a).kind = .member) (live : (j.data x t).kind.live) :
    member j.A x t := by
  by_cases eq : j.h x t = a
  · change (j.A.F (j.h x t)).kind = _
    rw [eq]; exact mem
  obtain ⟨i,e,step⟩ := step_in (zero_le.trans_lt Et) ck (by rw [mem]; decide) left eq
  have m : i.center.2.kind = .member := by rw [e]; exact mem
  rcases after_member step m with h|h
  · exact h
  exact (live.2 h.1).elim

/-- A member now, and live just before: it was a member, unless it had the last age. -/
theorem member_off (Et : E < t) (ck : guard j.M j.h x t true)
    (left : leftValue j.h x t a) (mem : member j.A x t) (live : (j.A.F a).kind.live)
    (young : (j.A.F a).age.val < j.s.U-1) : (j.A.F a).kind = .member := by
  by_cases eq : j.h x t = a
  · rw [←eq]; exact mem
  have now : (j.data x t).kind = .member := mem
  obtain ⟨i,e,step⟩ := step_in (zero_le.trans_lt Et) ck live.1 left eq
  have old : i.center.2.kind.live := by rw [e]; exact live
  rcases step.switch old (by rw [now]; trivial) with h|h
  · have k : i.center.2.kind = .member := h.1.trans now
    rw [e] at k; exact k
  have cut := h.1
  change Twelve.cut j.s i.center.2.repair.age.val at cut
  rw [e] at cut
  change Twelve.cut j.s (j.A.F a).age.val at cut
  unfold Twelve.cut at cut
  omega

/-- Two ages at most n steps apart on the circle. -/
def round (U n A B : ℕ) : Prop := (B ≤ A+n ∧ A ≤ B+n) ∨ A+U ≤ B+n ∨ B+U ≤ A+n

/-- What is known of one site over [lo,hi]: guarded reads, members at inner places, no live non-member of
the last age. -/
structure Tame (j : Stage p d) (x : ℤ) (lo hi : Time) : Prop where
  ck : ∀ w ∈ Set.Icc lo hi, guard j.M j.h x w true
  young : ∀ w ∈ Set.Icc lo hi, ¬member j.A x w → (j.A.F (j.h x w)).kind.live →
    (j.A.F (j.h x w)).age.val < j.s.U-1
  inner : ∀ w ∈ Set.Icc lo hi, member j.A x w →
    0 < place (spot j x w) ∧ place (spot j x w) < j.s.Q-1

/-- A member now or just before. -/
def Held (j : Stage p d) (x : ℤ) (t : Time) : Prop :=
  member j.A x t ∨ ∃ a, leftValue j.h x t a ∧ (j.A.F a).kind = .member

/-- A member less than a dwell before t. -/
def Seat (j : Stage p d) (x : ℤ) (t s : Time) : Prop := s ≤ t ∧ t < s+j.s.high ∧ member j.A x s

variable {lo hi : Time} {dir : Bool}

theorem pair_on (X : Tame j x lo hi) (Y : Tame j y lo hi) (sx : s ∈ Set.Icc lo hi) (sy : w ∈ Set.Icc lo hi)
    (m : member j.A x s) (sib : siblings (spot j x s) (spot j y w) dir) :
    member j.A y w ∧ round j.s.U 1 (spot j x s).age.on (spot j y w).age.on := by
  have near₀ := near_on (sibling_offset sib)
  refine ⟨?_,by unfold round; omega⟩
  by_contra no
  obtain ⟨p₀,p₁⟩ := X.inner s sx m
  have old := (mixed_ages (legal_spot j x s) (legal_spot j y w) sib (link_place sib p₀ p₁) m no).2
  have := Y.young w sy no sib.2.1
  change (spot j y w).age.val < _ at this
  omega

theorem left_near {l t : Time} (lt : l < t) (la : leftValue j.h x t a) (lc : leftValue j.h y t c) :
    ∃ s, l < s ∧ s < t ∧ j.h x s = a ∧ j.h y s = c := by
  obtain ⟨b,bt,hb⟩ := la
  obtain ⟨b',bt',hb'⟩ := lc
  obtain ⟨s,s₀,s₁⟩ := exists_between (max_lt lt (max_lt bt bt'))
  exact ⟨s,(le_max_left _ _).trans_lt s₀,s₁,
    hb s (((le_max_left _ _).trans (le_max_right _ _)).trans_lt s₀) s₁,
    hb' s (((le_max_right _ _).trans (le_max_right _ _)).trans_lt s₀) s₁⟩

theorem Held.on (lt : lo < t) (th : t ≤ hi) (X : Tame j x lo hi)
    (h : Held j x t) (live : (j.A.F (j.h x t)).kind.live) : member j.A x t := by
  rcases h with h|⟨a,la,m⟩
  · exact h
  exact member_on lt (X.ck t ⟨lt.le,th⟩) la m live

theorem Held.off (lt : lo < t) (th : t ≤ hi) (X : Tame j x lo hi)
    (h : Held j x t) (la : leftValue j.h x t a) (live : (j.A.F a).kind.live) : (j.A.F a).kind = .member := by
  rcases h with h|⟨c,lc,m⟩
  · by_cases k : (j.A.F a).kind = .member
    · exact k
    obtain ⟨s,ls,st,e,_⟩ := left_near lt la la
    refine member_off lt (X.ck t ⟨lt.le,th⟩) la h live ?_
    have := X.young s ⟨ls.le,st.le.trans th⟩ (by unfold member; change ¬(j.A.F (j.h x s)).kind = _; rwa [e])
      (by rwa [e])
    rwa [e] at this
  rw [left_unique la lc]; exact m

/-- One pair of former siblings. -/
theorem former_on (lt : lo+j.s.high < t) (th : t ≤ hi)
    (X : Tame j x lo hi) (Y : Tame j y lo hi) (h : Held j x t)
    (la : leftValue j.h x t a) (lc : leftValue j.h y t c)
    (sib : siblings (j.A.F a).toCell (j.A.F c).toCell dir) :
    Held j y t ∧ ∃ s s', Seat j x t s ∧ Seat j y t s' ∧
      round j.s.U 1 (spot j x s).age.on (spot j y s').age.on := by
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have early : lo < t := (lt_add_of_pos_right _ pos).trans lt
  have ma := h.off early th X la sib.1
  have back : max lo (t-j.s.high) < t := max_lt early (tsub_lt_self (zero_le.trans_lt early) pos)
  obtain ⟨s,ls,st,ea,ec⟩ := left_near back la lc
  have win : s ∈ Set.Icc lo hi := ⟨((le_max_left _ _).trans_lt ls).le,st.le.trans th⟩
  have ms : member j.A x s := by change (j.A.F (j.h x s)).kind = _; rwa [ea]
  have sib' : siblings (spot j x s) (spot j y s) dir := by
    change siblings (j.A.F (j.h x s)).toCell (j.A.F (j.h y s)).toCell dir
    rwa [ea,ec]
  obtain ⟨my,r⟩ := pair_on X Y win win ms sib'
  have ts : t < s+j.s.high := by
    have := tsub_lt_iff_right (a:=t) (b:=j.s.high) (c:=s) (by
      exact (le_add_self.trans lt.le)) |>.mp ((le_max_right _ _).trans_lt ls)
    exact this
  refine ⟨.inr ⟨c,lc,?_⟩,s,s,⟨st.le,ts,ms⟩,⟨st.le,ts,my⟩,r⟩
  rw [←ec]; exact my

theorem level_on (th : t ∈ Set.Icc lo hi) (X : Tame j x lo hi) (Y : Tame j y lo hi)
    (m : member j.A x t) (sib : siblings (spot j x t) (spot j y t) dir) :
    Held j y t ∧ ∃ s s', Seat j x t s ∧ Seat j y t s' ∧
      round j.s.U 1 (spot j x s).age.on (spot j y s').age.on := by
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  obtain ⟨my,r⟩ := pair_on X Y th th m sib
  exact ⟨.inl my,t,t,⟨le_rfl,lt_add_of_pos_right _ pos,m⟩,⟨le_rfl,lt_add_of_pos_right _ pos,my⟩,r⟩

/-- One link. -/
theorem trail_step (lt : lo+j.s.high < t) (uh : u ≤ hi)
    (X : Tame j x lo hi) (Y : Tame j y lo hi) (h : Held j x t) (l : link j.A ⟨x,t⟩ ⟨y,u⟩) :
    Held j y u ∧ ∃ s s', Seat j x t s ∧ Seat j y u s' ∧
      round j.s.U 1 (spot j x s).age.on (spot j y s').age.on := by
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have early : lo < t := (lt_add_of_pos_right _ pos).trans lt
  have tu : t ≤ u := (Fifteen.displacement j.A _ _ l).1
  have th := tu.trans uh
  rcases l with ⟨eq,tu',live,_,flat⟩|(⟨eq,_,g,_⟩|⟨eq,_,g,_⟩)|⟨_,_,r,site,_,_,_,par⟩
  · -- up the column
    change x = y at eq
    subst eq
    have m := h.on early th X live
    have same : ∀ s, t ≤ s → s < u → j.h x s = j.h x t := by
      intro s ts su
      by_contra no
      obtain ⟨w,tw,ws,sw⟩ := change_between j.ground.regular.right ts no
      exact flat w ⟨tw,ws.trans_lt su⟩ sw
    have lv : leftValue j.h x u (j.h x t) := ⟨t,tu',fun s ts su => same s ts.le su⟩
    obtain ⟨s,s₀,s₁⟩ := exists_between (max_lt tu' (tsub_lt_self (zero_le.trans_lt tu') pos))
    have ts := ((le_max_left _ _).trans_lt s₀).le
    have eq := same s ts s₁
    have us : u < s+j.s.high := (tsub_lt_iff_right (le_add_self.trans (lt.le.trans tu))).mp
      ((le_max_right _ _).trans_lt s₀)
    refine ⟨.inr ⟨_,lv,m⟩,t,s,⟨le_rfl,lt_add_of_pos_right _ pos,m⟩,⟨s₁.le,us,?_⟩,?_⟩
    · change (j.A.F (j.h x s)).kind = _
      rw [eq]; exact m
    rw [spot_congr eq]
    exact .inl ⟨by omega,by omega⟩
  · change t = u at eq
    subst eq
    rcases g with g|⟨a,c,la,lc,g⟩
    · exact level_on ⟨early.le,th⟩ X Y (h.on early th X g.1) g
    exact former_on lt th X Y h la lc g
  · change u = t at eq
    subst eq
    rcases g with g|⟨a,c,la,lc,g⟩
    · exact level_on ⟨early.le,th⟩ X Y (h.on early th X g.2.1) (Thirteen.swap _ _ _ g)
    exact former_on lt th X Y h lc la (Thirteen.swap _ _ _ g)
  -- a birth
  change x = Ten.shift y r j.A.M.B at site
  obtain ⟨_,sib,_⟩ := parent_site j.A.M.L j.A.F par
  rw [←site] at sib
  have m := h.on early th X sib.2.1
  obtain ⟨my,near₀⟩ := pair_on X Y ⟨early.le,th⟩ ⟨early.le.trans tu,uh⟩ m (Thirteen.swap _ _ _ sib)
  exact ⟨.inl my,t,u,⟨le_rfl,lt_add_of_pos_right _ pos,m⟩,⟨le_rfl,lt_add_of_pos_right _ pos,my⟩,near₀⟩
end
end Gacs.Paper.Frontier.Stage
#print axioms Gacs.Paper.Frontier.Stage.trail_step
