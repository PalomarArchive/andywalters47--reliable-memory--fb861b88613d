module

public import Gacs.Paper.Gap15.ClockPriorBase

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.WingLine
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal Control
noncomputable section
set_option maxRecDepth 4000
set_option maxHeartbeats 1300000
variable {p : Design} {e : ℝ} {j : Stage p e}
  {o x y : ℤ} {a b t u v w l : Time} {d hue : Bool} {s : Level}

def badge (d hue : Bool) (q : Cell s) :=
  q.color = hue ∧ (q.kind = .growth d ∨ (q.kind = .member ∧ q.growing d = true))

/-- Link projection, applied only to actual pairs of reads, with no assertion
about other histories, other turns, adjacent members or crossing a cut. -/
def Tie (j : Stage p e) : Prop :=
  ∀ x y t u b D, let q := headAt j.r j.h ⟨x,t⟩
                 let z := headAt j.r j.h ⟨y,u⟩
                 siblings q z b → sameWork q z b → q.kind = .growth D →
                 z.color = q.color ∧ (z.kind = .member ∨ z.kind = .growth D)

theorem tied (j : Stage p e) : Tie j := by
  intro x y v u side d q z kin work k
  by_cases m : z.kind = .member
  · have first := j.legal_read x v
    have second := j.legal_read y u
    change Twelve.legal q.toHead at first
    change Twelve.legal z.toHead at second
    unfold Twelve.legal at first second
    rw [show q.toHead.kind = _ from k] at first
    rw [show z.toHead.kind = _ from m] at second
    have go : (!side) = d := by
      have addr := work.2.1
      cases d <;> cases side <;> try rfl
      all_goals simp [Twelve.arm,innerAddr,usual,sign] at first second addr; omega
    rw [← go] at k
    exact ⟨kin.2.2.2.1.symm,.inl m⟩
  have ar : Thirteen.along q.kind := by cases d <;> simp [k,Thirteen.along]
  have ng : z.kind ≠ .germ := fun h => (show q.kind ≠ .germ by simp [k]) (work.2.2.1.mpr h)
  have br : Thirteen.along z.kind := by
    have live := kin.2.1
    cases h : z.kind <;> simp [h,Thirteen.along,Kind.live] at live m ng ⊢
  have w := work.2.2.2.2.2 br ar
  exact ⟨kin.2.2.2.1.symm,.inr (w.1.trans k)⟩

theorem touch (tie : Tie j) (side : Bool)
    (kin : siblings (headAt j.r j.h ⟨x,v⟩) (headAt j.r j.h ⟨y,u⟩) side)
    (work : sameWork (headAt j.r j.h ⟨x,v⟩) (headAt j.r j.h ⟨y,u⟩) side)
    (arm : (headAt j.r j.h ⟨x,v⟩).kind ≠ .member)
    (here : badge d hue (headAt j.r j.h ⟨x,v⟩)) :
    badge d hue (headAt j.r j.h ⟨y,u⟩) := by
  have k := here.2.resolve_right (fun h => arm h.1)
  obtain ⟨word,role⟩ := tie _ _ _ _ side d kin work k
  refine ⟨word.trans here.1,?_⟩
  rcases role with m|z
  · right
    have first := j.legal_read x v
    have second := j.legal_read y u
    change Twelve.legal (headAt j.r j.h ⟨x,v⟩).toHead at first
    change Twelve.legal (headAt j.r j.h ⟨y,u⟩).toHead at second
    unfold Twelve.legal at first second
    rw [show (headAt j.r j.h ⟨x,v⟩).toHead.kind = _ from k] at first
    rw [show (headAt j.r j.h ⟨y,u⟩).toHead.kind = _ from m] at second
    have go : (!side) = d := by
      have addr := work.2.1
      cases d <;> cases side <;> try rfl
      all_goals simp [Twelve.arm,innerAddr,usual,sign] at first second addr; omega
    refine ⟨m,?_⟩
    rw [← go] at k ⊢
    exact (work.2.2.2.2.1 m k).1
  exact .inl z

theorem older {i : Ten.Input (Control.S s)} {z : Control.D s}
    (act : Control.Follows i z) (live : i.center.2.kind.live)
    (out : badge d hue z.core.val) (arm : z.kind ≠ .member) :
    badge d hue i.center.2.core.val := by
  have kind := out.2.resolve_right (fun h => arm h.1)
  have l : z.kind.live := by change z.core.val.kind.live; rw [kind];constructor <;> simp
  rcases (act.survivor live l).2 with ⟨_,go⟩|⟨_,_,cut⟩
  · have eq : z.core.val = (Control.writeCore i (Control.liveCore i)).val := by
      obtain ⟨a,h⟩ := act.on l.1
      rw [h,Control.put_core,go];rfl
    have same : z.kind = i.center.2.kind := congrArg (fun c => c.kind) eq
    have old : i.center.2.kind = .growth d := same.symm.trans kind
    refine ⟨?_,.inl old⟩
    exact (act.live_hue live l.1).symm.trans out.1
  exact False.elim (arm (act.kind.trans (by rw [cut];rfl)))

variable (j : Stage p e)
theorem motion (tie : Tie j) (tag : badge d hue (headAt j.r j.h ⟨x,u⟩)) (outside : (headAt j.r j.h ⟨x,u⟩).kind ≠ .member) {o : ℤ} (k : ℕ)
    (act : Control.Follows (j.inputAt x u) (j.data x v))
    (old : eligible (Control.cells (j.inputAt x u)).center (noSplitWait (Control.cells (j.inputAt x u))))
    (now : resident j.r j.h o ⟨x,v⟩) :
    let q : Event := ⟨x,u⟩
    let z : Event := ⟨x,v⟩
    resident j.r j.h o q ∧ radius j.r j.h z = radius j.r j.h q ∧
    ((age j.r j.h z k = age j.r j.h q k ∧ j.calls x v + 1 ≤ j.calls x u) ∨
     (age j.r j.h q k+1 = age j.r j.h z k ∧ j.calls x v ≤ p₁) ∨
     (age j.r j.h z k = age j.r j.h q k ∧ j.calls x v ≤ Seventeen.pause ∧
       ∃ y, resident j.r j.h o ⟨y,u⟩ ∧ badge d hue (headAt j.r j.h ⟨y,u⟩) ∧ DelayLink j.r j.h ⟨y,u⟩ q k k)) := by
  dsimp only
  let w := j.inputAt x u
  have alive : (j.data x v).kind.live := now.1
  have high : (Control.cells w).center.age.val < j.s.U-1 := old.2.2.2.1
  have cold : (Control.cells w).center.frozen.val = 0 := old.2.1
  obtain ⟨kind,addr,a,n⟩ := open_motion act old.1 alive cold high
  have was : resident j.r j.h o ⟨x,u⟩ := by
    refine ⟨old.1,fun e => now.2.1 (kind.symm.trans e),?_⟩
    change x = o + (Control.cells w).center.addr.val * (j.s.B:ℤ)
    rw [addr]
    exact now.2.2
  refine ⟨was,congrArg (fun a : Address j.s => (a.val-center j.s).natAbs) addr.symm,?_⟩
  let q := shoulderMarch (Control.cells w) w.center.2.marchWait
  have a' : q.1.age = (j.data x v).repair.age := a
  have n' : q.2 = (j.data x v).marchWait := n now.2.1 old.2.2.2.2
  have level (c : q.1.age = (Control.cells w).center.age) :
      age j.r j.h ⟨x,v⟩ k = age j.r j.h ⟨x,u⟩ k :=
    congrArg (fun t : Age j.s => t.val + k*j.s.U) (a'.symm.trans c)
  rcases march_cases (Control.cells w) w.center.2.marchWait cold high with
    ⟨s,c⟩|⟨s,c⟩|⟨s,c,b,on,pair,stop⟩
  · exact .inl ⟨level s,by unfold calls;rw [← n'];exact c⟩
  · refine .inr (.inl ⟨?_,by unfold calls;rw [← n'];exact c⟩)
    change (Control.cells w).center.age.val + k*j.s.U+1 = (j.data x v).repair.age.val + k*j.s.U
    rw [← a',show q.1.age.val = _ from s,add_right_comm]
  refine .inr (.inr ⟨level s,by unfold calls;rw [← n'];exact c,Ten.shift x b j.M.B,?_,?_,?_⟩)
  all_goals
    have adj : (j.inputAt x u).adjacent b = true := on
    have seen : ((j.inputAt x u).side b).2 = j.data (Ten.shift x b j.M.B) u := (nearby adj).2
    have read : (Control.cells w).side b = headAt j.r j.h ⟨Ten.shift x b j.M.B,u⟩ :=
      congrArg (fun z => z.repair.toCell) seen
    have work := old.input b adj pair stop
    rw [read] at pair stop work
    have l : Ten.shift x b j.M.B = x+sign b*j.s.B := by
      change Ten.shift x b j.s.B = _
      cases b <;> simp [Ten.shift,sign,sub_eq_add_neg]
  · exact same_base (u:=b) was work l pair
  · exact touch tie b pair work outside tag
  exact wait_link (dir:=b) was.2.1 work old.2.2.2.1 l pair stop k

theorem paying (tie : Tie j) (tag : badge d hue (headAt j.r j.h ⟨x,w⟩)) (outside : (headAt j.r j.h ⟨x,w⟩).kind ≠ .member)
    (st : Seven.nextSwitch j.h x w v) (lag : v ≤ w+j.s.high)
    (start : w ≤ u) (wait : u+j.s.low/4 ≤ v) (near : v ≤ u+j.s.high)
    (act : Control.Follows (j.inputAt x u) (j.data x v))
    (now : j.priorCell o a ⟨x,v⟩)
    (old : j.priorCell o a ⟨x,w⟩)
    (price : splitBalance j.r j.h b ⟨x,w⟩ (j.calls x w))
    (free : (headAt j.r j.h ⟨x,w⟩).frozen.val = 0)
    (read : ∀ y, badge d hue (headAt j.r j.h ⟨y,u⟩) → j.priorCell o a ⟨y,u⟩ → splitBalance j.r j.h b ⟨y,u⟩ 0)
    (begun : a ≤ w) (young : (headAt j.r j.h ⟨x,w⟩).age.val < j.s.U-1) :
    splitBalance j.r j.h b ⟨x,v⟩ (j.calls x v) := by
  have pos : 0 < j.s.low := (limits j.s).2.2.1
  have early : u < v := (lt_add_of_pos_right _ (by positivity : 0 < j.s.low/4)).trans_le wait
  have eq := throughout j.ground.regular.right st start early
  obtain ⟨head,count,ag,rad⟩ := j.data_eq eq 0
  have valid : eligible (headAt j.r j.h ⟨x,u⟩)
      (noSplitWait (Control.cells (j.inputAt x u))) := by
    rw [head]
    exact ⟨old.1.1,free,.inl (j.prior_age old begun),young,old.2.1⟩
  obtain ⟨_,stay,kind⟩ := motion j tie (by rw [head];exact tag) (by rw [head];exact outside) 0 act valid now.1
  have dist := stay.trans rad
  rcases kind with ⟨same,c⟩|⟨next,c⟩|⟨same,c,y,place,other,line⟩
  · apply price.count lag (same.trans ag) dist
    have next : (headAt j.r j.h ⟨x,v⟩).age.val < j.s.U-1 := by
      have eq := same.trans ag
      simp only [age,zero_mul,add_zero] at eq
      exact eq.trans_lt young
    rw [cutCalls_young _ next,cutCalls_young _ young]
    exact c.trans_eq count
  · rw [ag] at next
    exact price.tick lag (march_range _).1 next dist c
  apply j.prior_link now wait near _ place (j.calm_link place valid.2.2.2 line) c (read _ other)
  unfold DelayLink at line ⊢
  rw [same,stay]
  exact line

theorem issuing (tie : Tie j) (tag : badge d hue (headAt j.r j.h ⟨x,v⟩)) (now : j.priorCell o a ⟨x,v⟩)
    (lag : u+j.s.low/4 ≤ v) (near : v ≤ u+j.s.high)
    (act : Control.Follows (j.inputAt x u) (j.data x v))
    (sleep : (j.data x u).kind = .latent)
    (out : (headAt j.r j.h ⟨x,v⟩).kind ≠ .member)
    (read : ∀ y, badge d hue (headAt j.r j.h ⟨y,u⟩) → j.priorCell o a ⟨y,u⟩ → splitBalance j.r j.h b ⟨y,u⟩ 0) :
    splitBalance j.r j.h b ⟨x,v⟩ (j.calls x v) := by
  have early := early_of_calm (now.2.1.resolve_right out)
  obtain ⟨b₀,y,r,loc,same,rad,kin,_⟩ := j.arm_issuer act sleep now.1 out early
  have short : j.calls x v ≤ Seventeen.pause :=
    (first_phase act sleep now.1.1 now.1.2.1 out).1.le
  have holds := kin.2.2.1.resolve_right (fun cut => by
    have g := congrArg Fin.val same
    rcases cut.crossing with h|h
    · exact early.ne (g.symm.trans h.2.2)
    exact early.ne h.2.2)
  have paid := touch tie b₀ kin holds out tag
  exact j.prior_link now lag near ⟨loc,.inl ⟨by unfold age; rw [same],rad⟩⟩ r
    (.inl (same.symm ▸ now.2.1.resolve_right out)) short (read y paid)

variable {j : Stage p e}
/-- A high member or an extension still obliged to expose its inward neighbour. -/
def event (d hue : Bool) (j : Stage p e) (o : ℤ) (l a b : Time) :=
  ∃ x v, a ≤ v ∧ v ≤ b ∧ j.priorCell o l ⟨x,v⟩ ∧
    badge d hue (headAt j.r j.h ⟨x,v⟩) ∧
    ((headAt j.r j.h ⟨x,v⟩).kind = .member ∨
      (headAt j.r j.h ⟨x,v⟩).age.val + 2*j.s.Q ≤ Gap15.stopAt j.s)

structure Free (d hue : Bool) (j : Stage p e) (o : ℤ) (l a b : Time) : Prop where
  tie : Tie j
  dry : j.clearBand o a b
  early : l ≤ a
  no : ¬event d hue j o l a b

variable (r : Free d hue j o l a b)
include r

def due (j : Stage p e) (a : Time) :=
  EarlyStrip.margin j a+(splitSpan j.s:Time)*j.s.high

theorem Free.base (x : ℤ) (v : Time) (lo : a ≤ v)
    (hi : v ≤ EarlyStrip.margin j a) (last : v ≤ b)
    (tag : badge d hue (headAt j.r j.h ⟨x,v⟩))
    (now : j.priorCell o l ⟨x,v⟩) :
    splitBalance j.r j.h (due j a) ⟨x,v⟩ (j.calls x v) := by
  have high := not_le.mp (fun h => r.no ⟨x,v,lo,last,now,tag,Or.inr h⟩)
  unfold Gap15.stopAt Gap15.shrinkAges at high
  apply add_le_add hi
  apply mul_le_mul_of_nonneg_right _ zero_le
  apply Nat.cast_le.mpr
  apply near_price j.s _ (cutCalls_cap _ (march_range _).2 (by decide))
  simp only [age,zero_mul,add_zero]
  omega

theorem Free.prior_call (late : EarlyStrip.margin j a < v) (hi : v ≤ b)
    (stamp : switch j.h x w)
    (st : Seven.nextSwitch j.h x w v) (lag : v ≤ w+j.s.high)
    (start : w ≤ u) (wait : u+j.s.low/4 ≤ v) (near : v ≤ u+j.s.high)
    (act : Control.Follows (j.inputAt x u) (j.data x v))
    (tag : badge d hue (headAt j.r j.h ⟨x,v⟩))
    (now : j.priorCell o l ⟨x,v⟩)
    (price : badge d hue (headAt j.r j.h ⟨x,w⟩) → j.priorCell o l ⟨x,w⟩ → splitBalance j.r j.h (due j a) ⟨x,w⟩ (j.calls x w))
    (read : ∀ y, badge d hue (headAt j.r j.h ⟨y,u⟩) → j.priorCell o l ⟨y,u⟩ → splitBalance j.r j.h (due j a) ⟨y,u⟩ 0) :
    splitBalance j.r j.h (due j a) ⟨x,v⟩ (j.calls x v) := by
  have deep := EarlyStrip.deep late
  have old := EarlyStrip.old late lag
  have begun : a ≤ w := le_self_add.trans old.le
  have limit := st.1.le.trans hi
  have m : (headAt j.r j.h ⟨x,v⟩).kind ≠ .member :=
    fun h => r.no ⟨x,v,begun.trans st.1.le,hi,now,tag,.inl h⟩
  rcases (j.arm_back r.dry deep hi now.1 m stamp st).2 with was|⟨off,_⟩
  · have young := was.2.2.trans_lt (now.2.1.resolve_right m)
    have after : a+3*j.s.high < w := by
      unfold EarlyStrip.margin at late
      have pos := j.M.P.pos.trans_le j.M.P.ordered
      change 0 < j.s.high at pos
      rify at pos late lag ⊢
      linarith only [pos,late,lag]
    have cold := j.cold_arm r.dry after limit was.1 was.2.1
    have prior := j.old_read st start wait act now was.1 (.inl young) cold
    have pos : 0 < j.s.low := (limits j.s).2.2.1
    have early : u < v := (lt_add_of_pos_right _ (by positivity : 0 < j.s.low/4)).trans_le wait
    have same := (j.data_eq (throughout j.ground.regular.right st start early) 0).1
    have preg : badge d hue (headAt j.r j.h ⟨x,u⟩) := older act (by
      change (headAt j.r j.h ⟨x,u⟩).kind.live
      rw [same];exact was.1.1) tag m
    rw [same] at preg
    exact paying j r.tie preg was.2.1 st lag start wait near act now prior (price preg prior) cold read (r.early.trans begun) (early_of_calm young)
  have on := (j.late_prior r.dry deep hi now.1 st).1
  have old : (j.data x w).kind = .latent :=
    by_contradiction fun n => off ⟨(p.present j.n _).mp on,n⟩
  have pos : 0 < j.s.low := (limits j.s).2.2.1
  have early : u < v := (lt_add_of_pos_right _ (by positivity : 0 < j.s.low/4)).trans_le wait
  have eq := throughout j.ground.regular.right st start early
  apply issuing j r.tie tag now wait near act _ m read
  change j.h x u = j.h x w at eq
  unfold data
  rw [eq]; exact old

theorem Free.consult
    (lo : a ≤ v) (hi : v ≤ b) (tag : badge d hue (headAt j.r j.h ⟨x,v⟩))
    (now : j.priorCell o l ⟨x,v⟩)
    (seen : ∀ w, a ≤ w → w ≤ v → switch j.h x w →
      badge d hue (headAt j.r j.h ⟨x,w⟩) → j.priorCell o l ⟨x,w⟩ → splitBalance j.r j.h (due j a) ⟨x,w⟩ (j.calls x w)) :
    splitBalance j.r j.h (due j a) ⟨x,v⟩ 0 := by
  by_cases h : v ≤ EarlyStrip.margin j a
  · exact (r.base x v lo h hi tag now).at_read le_self_add (march_range _).1 rfl rfl
  have early := EarlyStrip.deep (lt_of_not_ge h)
  have g : a+2*j.s.high < v := lt_of_not_ge early
  rw [two_mul,← add_assoc] at g
  obtain ⟨_,lt,rem,stamp⟩ := Gap15.recent_live j.ground
    (j.clear_view r.dry _ _ early hi now.1) now.1.1 (le_add_self.trans g.le)
  obtain ⟨s,sv,sw,eq,last⟩ := Thirteen.latest j.ground.regular.right j.ground.regular.finite x v
  have near : v < s+j.s.high := rem.trans_le (add_le_add_left (last _ lt stamp) _)
  have paid := seen s (le_self_add.trans (le_of_add_le_add_right (g.le.trans near.le))) sv sw
  obtain ⟨same,_,level,rad⟩ := j.data_eq eq 0
  have before : j.priorCell o l ⟨x,s⟩ := by
    refine ⟨?_,?_,now.2.2.prev sv level⟩
    · simpa only [resident,same] using now.1
    rw [← same]
    exact now.2.1
  exact (paid (by rw [← same];exact tag) before).at_read near.le (march_range _).1 level.symm rad.symm


theorem Free.carry
    (lo : a ≤ v) (hi : v ≤ b) (sw : switch j.h x v) (tag : badge d hue (headAt j.r j.h ⟨x,v⟩))
    (now : j.priorCell o l ⟨x,v⟩) :
    splitBalance j.r j.h (due j a) ⟨x,v⟩ (j.calls x v) := by
  obtain ⟨n,rfl⟩ := switches_integer j.gridline sw
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    rcases le_or_gt (n:Time) (EarlyStrip.margin j a) with small|late
    · exact r.base x n lo small hi tag now
    have pos : (0:Time) < n := zero_le.trans_lt late
    obtain ⟨w,stamp,next,_⟩ := Thirteen.prior j.ground.regular.finite pos sw
    obtain ⟨here,lag,paid⟩ := j.late_prior r.dry (EarlyStrip.deep late) hi now.1 next
    obtain ⟨_,g⟩ := j.clear_view r.dry _ _ (EarlyStrip.deep late) hi now.1 n le_rfl
      (lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered))
    obtain ⟨u,wu,un,lim,_,hit⟩ := observation j.ground.tests j.ground.regular.right
      j.ground.regular.finite stamp next here g
    have early : u < n := (lt_add_of_pos_right _ (by
      have := j.M.P.pos; positivity : 0 < j.M.P.lower/4)).trans_le un
    have before : a ≤ w := le_self_add.trans paid.le
    have prev (y : ℤ) (m : Time) (first : a ≤ m) (short : m < n)
        (h : switch j.h y m) (col : badge d hue (headAt j.r j.h ⟨y,m⟩)) (p : j.priorCell o l ⟨y,m⟩) : splitBalance j.r j.h (due j a) ⟨y,m⟩ (j.calls y m) := by
      obtain ⟨l,rfl⟩ := switches_integer j.gridline h
      exact ih l (by exact_mod_cast short) first (short.le.trans hi) h col p
    have near (y : ℤ) (col : badge d hue (headAt j.r j.h ⟨y,u⟩)) (p : j.priorCell o l ⟨y,u⟩) : splitBalance j.r j.h (due j a) ⟨y,u⟩ 0 :=
      r.consult (before.trans wu.le) (early.le.trans hi) col p
        (fun m l h => prev y m l (h.trans_lt early))
    have act := j.physical _ _ _ hit
    exact r.prior_call late hi stamp next lag wu.le un lim.le act tag now
      (prev x w before next.1 stamp) near

omit r in
theorem forced (tie : Tie j) (dry : j.clearBand o a b) (start : l ≤ a) (long : due j a < v)
    (hi : v ≤ b) (tag : badge d hue (headAt j.r j.h ⟨x,v⟩))
    (now : j.priorCell o l ⟨x,v⟩) : event d hue j o l a b := by
  by_contra bad
  have r : Free d hue j o l a b := ⟨tie,dry,start,bad⟩
  have lo : a ≤ v := (le_self_add.trans le_self_add).trans long.le
  have paid := r.consult lo hi tag now (fun _ l h => r.carry l (h.trans hi))
  exact long.not_ge (le_self_add.trans paid)
end
end Gacs.Paper.Frontier.Stage.WingLine
