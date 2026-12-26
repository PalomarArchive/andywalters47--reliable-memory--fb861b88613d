module

public import Cont.Younger
public import Estuary23.NearPrice23
public import Estuary23.InkMargin23

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.WingLine
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal Control
noncomputable section
set_option maxRecDepth 4000
set_option maxHeartbeats 1300000
variable {p : Design} {e : ℝ} {j : Stage p e}
  {o x y : ℤ} {a b t u v w l : Time} {d hue : Bool} {s : Level}

variable (j : Stage p e)
theorem payingBound (tie : Tie j) (tag : badge d hue (headAt j.r j.h ⟨x,w⟩)) (outside : (headAt j.r j.h ⟨x,w⟩).kind ≠ .member)
    (st : Seven.nextSwitch j.h x w v) (lag : v ≤ w+j.s.high)
    (start : w ≤ u) (wait : u+j.s.low/4 ≤ v) (near : v ≤ u+j.s.high)
    (act : Control.Follows (j.inputAt x u) (j.data x v))
    (now : j.priorCell o a ⟨x,v⟩)
    (old : j.priorCell o a ⟨x,w⟩)
    (price : splitBalance j.r j.h b ⟨x,w⟩ (j.calls x w))
    (free : (headAt j.r j.h ⟨x,w⟩).frozen.val = 0)
    (limit : (headAt j.r j.h ⟨x,v⟩).age.val ≤ Gap15.stopAt j.s)
    (read : ∀ y, (headAt j.r j.h ⟨y,u⟩).age.val ≤ Gap15.stopAt j.s → badge d hue (headAt j.r j.h ⟨y,u⟩) → j.priorCell o a ⟨y,u⟩ → splitBalance j.r j.h b ⟨y,u⟩ 0)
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
  apply j.prior_link now wait near _ place (j.calm_link place valid.2.2.2 line) c (read _ (by
    rcases line.2 with ⟨e,_⟩|⟨e,_⟩ <;> simp only [age,zero_mul,add_zero] at e same <;> omega) other)
  unfold DelayLink at line ⊢
  rw [same,stay]
  exact line

theorem issuingBound (tie : Tie j) (tag : badge d hue (headAt j.r j.h ⟨x,v⟩)) (now : j.priorCell o a ⟨x,v⟩)
    (lag : u+j.s.low/4 ≤ v) (near : v ≤ u+j.s.high)
    (act : Control.Follows (j.inputAt x u) (j.data x v))
    (sleep : (j.data x u).kind = .latent)
    (out : (headAt j.r j.h ⟨x,v⟩).kind ≠ .member)
    (limit : (headAt j.r j.h ⟨x,v⟩).age.val ≤ Gap15.stopAt j.s)
    (read : ∀ y, (headAt j.r j.h ⟨y,u⟩).age.val ≤ Gap15.stopAt j.s → badge d hue (headAt j.r j.h ⟨y,u⟩) → j.priorCell o a ⟨y,u⟩ → splitBalance j.r j.h b ⟨y,u⟩ 0) :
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
    (.inl (same.symm ▸ now.2.1.resolve_right out)) short (read y (same.symm ▸ limit) paid)

variable {j : Stage p e}

variable {j : Stage p e}
def eventBound (d hue : Bool) (j : Stage p e) (o : ℤ) (l a b : Time) :=
  ∃ x v, a ≤ v ∧ v ≤ b ∧ j.priorCell o l ⟨x,v⟩ ∧
    badge d hue (headAt j.r j.h ⟨x,v⟩) ∧
    ((headAt j.r j.h ⟨x,v⟩).kind = .member ∧ (headAt j.r j.h ⟨x,v⟩).age.val ≤ Gap15.stopAt j.s ∨
      (headAt j.r j.h ⟨x,v⟩).age.val + 2*j.s.Q ≤ Gap15.stopAt j.s)

structure TightFreeBound (d hue : Bool) (j : Stage p e) (o : ℤ) (l a b : Time) : Prop where
  tie : Tie j
  dry : j.clearBand o a b
  early : l ≤ a
  no : ¬eventBound d hue j o l a b

variable (r : TightFreeBound d hue j o l a b)
include r

def tightDueBound (j : Stage p e) (a : Time) :=
  EarlyStrip.margin j a+(((j.s.U-Gap15.stopAt j.s)*134+403*j.s.Q:ℕ):Time)*j.s.high

theorem TightFreeBound.base (x : ℤ) (v : Time) (lo : a ≤ v)
    (hi : v ≤ EarlyStrip.margin j a) (last : v ≤ b)
    (tag : badge d hue (headAt j.r j.h ⟨x,v⟩))
    (now : j.priorCell o l ⟨x,v⟩) :
    splitBalance j.r j.h (tightDueBound j a) ⟨x,v⟩ (j.calls x v) := by
  have high := not_le.mp (fun h => r.no ⟨x,v,lo,last,now,tag,Or.inr h⟩)
  apply add_le_add hi
  apply mul_le_mul_of_nonneg_right _ zero_le
  apply Nat.cast_le.mpr
  have ca := cutCalls_cap (headAt j.r j.h ⟨x,v⟩) (show j.calls x v ≤ 133 from (march_range _).2) (by decide)
  have size := (stages j.s).1
  unfold splitReserve
  rw [show (atLevel p.base j.n).U = j.s.U from rfl, show (atLevel p.base j.n).Q = j.s.Q from rfl]
  simp only [age,zero_mul,add_zero]
  omega

theorem TightFreeBound.prior_call (late : EarlyStrip.margin j a < v) (hi : v ≤ b)
    (stamp : switch j.h x w)
    (st : Seven.nextSwitch j.h x w v) (lag : v ≤ w+j.s.high)
    (start : w ≤ u) (wait : u+j.s.low/4 ≤ v) (near : v ≤ u+j.s.high)
    (act : Control.Follows (j.inputAt x u) (j.data x v))
    (tag : badge d hue (headAt j.r j.h ⟨x,v⟩))
    (now : j.priorCell o l ⟨x,v⟩)
    (limit : (headAt j.r j.h ⟨x,v⟩).age.val ≤ Gap15.stopAt j.s)
    (price : badge d hue (headAt j.r j.h ⟨x,w⟩) → j.priorCell o l ⟨x,w⟩ → (headAt j.r j.h ⟨x,w⟩).age.val ≤ Gap15.stopAt j.s → splitBalance j.r j.h (tightDueBound j a) ⟨x,w⟩ (j.calls x w))
    (read : ∀ y, (headAt j.r j.h ⟨y,u⟩).age.val ≤ Gap15.stopAt j.s → badge d hue (headAt j.r j.h ⟨y,u⟩) → j.priorCell o l ⟨y,u⟩ → splitBalance j.r j.h (tightDueBound j a) ⟨y,u⟩ 0) :
    splitBalance j.r j.h (tightDueBound j a) ⟨x,v⟩ (j.calls x v) := by
  have deep := EarlyStrip.deep late
  have old := EarlyStrip.old late lag
  have begun : a ≤ w := le_self_add.trans old.le
  have tickLimit := st.1.le.trans hi
  have m : (headAt j.r j.h ⟨x,v⟩).kind ≠ .member :=
    fun h => r.no ⟨x,v,begun.trans st.1.le,hi,now,tag,.inl ⟨h,limit⟩⟩
  rcases (j.arm_back r.dry deep hi now.1 m stamp st).2 with was|⟨off,_⟩
  · have young := was.2.2.trans_lt (now.2.1.resolve_right m)
    have after : a+3*j.s.high < w := by
      unfold EarlyStrip.margin at late
      have pos := j.M.P.pos.trans_le j.M.P.ordered
      change 0 < j.s.high at pos
      rify at pos late lag ⊢
      linarith only [pos,late,lag]
    have cold := j.cold_arm r.dry after tickLimit was.1 was.2.1
    have prior := j.old_read st start wait act now was.1 (.inl young) cold
    have pos : 0 < j.s.low := (limits j.s).2.2.1
    have early : u < v := (lt_add_of_pos_right _ (by positivity : 0 < j.s.low/4)).trans_le wait
    have same := (j.data_eq (throughout j.ground.regular.right st start early) 0).1
    have preg : badge d hue (headAt j.r j.h ⟨x,u⟩) := older act (by
      change (headAt j.r j.h ⟨x,u⟩).kind.live
      rw [same];exact was.1.1) tag m
    rw [same] at preg
    exact payingBound j r.tie preg was.2.1 st lag start wait near act now prior (price preg prior (was.2.2.trans limit)) cold limit read (r.early.trans begun) (early_of_calm young)
  have on := (j.late_prior r.dry deep hi now.1 st).1
  have old : (j.data x w).kind = .latent :=
    by_contradiction fun n => off ⟨(p.present j.n _).mp on,n⟩
  have pos : 0 < j.s.low := (limits j.s).2.2.1
  have early : u < v := (lt_add_of_pos_right _ (by positivity : 0 < j.s.low/4)).trans_le wait
  have eq := throughout j.ground.regular.right st start early
  apply issuingBound j r.tie tag now wait near act _ m limit read
  change j.h x u = j.h x w at eq
  unfold data
  rw [eq]; exact old

theorem TightFreeBound.consult
    (lo : a ≤ v) (hi : v ≤ b) (tag : badge d hue (headAt j.r j.h ⟨x,v⟩))
    (now : j.priorCell o l ⟨x,v⟩)
    (limit : (headAt j.r j.h ⟨x,v⟩).age.val ≤ Gap15.stopAt j.s)
    (seen : ∀ w, a ≤ w → w ≤ v → switch j.h x w →
      badge d hue (headAt j.r j.h ⟨x,w⟩) → j.priorCell o l ⟨x,w⟩ → (headAt j.r j.h ⟨x,w⟩).age.val ≤ Gap15.stopAt j.s → splitBalance j.r j.h (tightDueBound j a) ⟨x,w⟩ (j.calls x w)) :
    splitBalance j.r j.h (tightDueBound j a) ⟨x,v⟩ 0 := by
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
  exact (paid (by rw [← same];exact tag) before (by rw [←same];exact limit)).at_read near.le (march_range _).1 level.symm rad.symm


theorem TightFreeBound.carry
    (limit : (headAt j.r j.h ⟨x,v⟩).age.val ≤ Gap15.stopAt j.s)
    (lo : a ≤ v) (hi : v ≤ b) (sw : switch j.h x v) (tag : badge d hue (headAt j.r j.h ⟨x,v⟩))
    (now : j.priorCell o l ⟨x,v⟩) :
    splitBalance j.r j.h (tightDueBound j a) ⟨x,v⟩ (j.calls x v) := by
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
        (h : switch j.h y m) (col : badge d hue (headAt j.r j.h ⟨y,m⟩)) (p : j.priorCell o l ⟨y,m⟩) (ageOK : (headAt j.r j.h ⟨y,m⟩).age.val ≤ Gap15.stopAt j.s) : splitBalance j.r j.h (tightDueBound j a) ⟨y,m⟩ (j.calls y m) := by
      obtain ⟨l,rfl⟩ := switches_integer j.gridline h
      exact ih l (by exact_mod_cast short) ageOK first (short.le.trans hi) h col p
    have near (y : ℤ) (ageOK : (headAt j.r j.h ⟨y,u⟩).age.val ≤ Gap15.stopAt j.s) (col : badge d hue (headAt j.r j.h ⟨y,u⟩)) (p : j.priorCell o l ⟨y,u⟩) : splitBalance j.r j.h (tightDueBound j a) ⟨y,u⟩ 0 :=
      r.consult (before.trans wu.le) (early.le.trans hi) col p ageOK
        (fun m l h => prev y m l (h.trans_lt early))
    have act := j.physical _ _ _ hit
    exact r.prior_call late hi stamp next lag wu.le un lim.le act tag now limit
      (prev x w before next.1 stamp) near


omit r in
theorem forcedYoungBound (tie : Tie j) (dry : j.clearBand o a b) (start : l ≤ a)
    (long : a+420*halfRead j.s ≤ v)
    (hi : v ≤ b) (tag : badge d hue (headAt j.r j.h ⟨x,v⟩))
    (now : j.priorCell o l ⟨x,v⟩)
    (young : (headAt j.r j.h ⟨x,v⟩).age.val ≤ Gap15.stopAt j.s) :
    eventBound d hue j o l a b := by
  by_contra bad
  have r : TightFreeBound d hue j o l a b := ⟨tie,dry,start,bad⟩
  have lo : a ≤ v := le_self_add.trans long
  have paid := r.consult lo hi tag now young (fun _ l h sw col p k => r.carry k l (h.trans hi) sw col p)
  let y := ((j.s.U-Gap15.stopAt j.s)*134:ℕ)
  have price : v+(y:Time)*j.s.high ≤ tightDueBound j a := by
    apply le_trans _ paid
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_right _ zero_le
    apply Nat.cast_le.mpr
    simp only [age,zero_mul,add_zero,splitReserve,y]
    have same : (atLevel p.base j.n).U = j.s.U := rfl
    omega
  have p : 0 < j.s.high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have q : 210*j.s.high ≤ halfRead j.s :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show 210 ≤ j.s.Q by have := (stages j.s).1; omega)) zero_le
  change v+(y:Time)*j.s.high ≤ EarlyStrip.margin j a+((y+403*j.s.Q:ℕ):Time)*j.s.high at price
  unfold EarlyStrip.margin at price
  rw [Nat.cast_add,add_mul,Nat.cast_mul 403,Nat.cast_ofNat,mul_assoc 403] at price
  change v+(y:Time)*j.s.high ≤ a+2820*j.s.high+((y:Time)*j.s.high+403*halfRead j.s) at price
  rify at p q price long ⊢
  linarith only [p,q,price,long]

end
end Gacs.Paper.Frontier.Stage.WingLine

namespace Gacs.Paper.Frontier.Stage.PaidWing
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open WingLine
open scoped Classical ENNReal Control
noncomputable section
set_option maxRecDepth 4000
set_option maxHeartbeats 1500000
variable {p : Design} {e : ℝ} {j : Stage p e}
  {o x y : ℤ} {a b t u v w l : Time} {n k : ℕ} {D dye : Bool}

def HomeMarginBound (j : Stage p e) (o : ℤ) (u b : Time) (D dye : Bool) :=
  ∃ t ∈ Set.Icc u b, ∃ y, Gap15.belonging j.A o y t ∧
    (j.s.process+1000000000000000*j.s.Q) < (j.data y t).core.val.age.val ∧
    (j.data y t).core.val.age.val ≤ Gap15.stopAt j.s ∧
    (j.data y t).core.val.growing D = true ∧ (j.data y t).core.val.color = dye

theorem landedMarginBound (tag : badge D dye (headAt j.r j.h ⟨x,v⟩))
    (young : (headAt j.r j.h ⟨x,v⟩).age.val ≤ Gap15.stopAt j.s)
    (member : (headAt j.r j.h ⟨x,v⟩).kind = .member)
    (paid : j.priorCell o l ⟨x,v⟩) (window : v ∈ Set.Icc u b)
    (price : l+((j.s.process+1000000000000000*j.s.Q:ℕ):Time)*(j.s.low/4) ≤ u) :
    HomeMarginBound j o u b D dye := by
  refine ⟨v,window,x,⟨?_,member⟩,?_,young,?_,tag.1⟩
  · change x-(headAt j.r j.h ⟨x,v⟩).addr.val*j.s.B = o
    exact sub_eq_iff_eq_add.mpr paid.1.2.2
  · by_contra! bad
    have q : age j.r j.h ⟨x,v⟩ 0 ≤ (j.s.process+1000000000000000*j.s.Q) := by unfold age; rw [zero_mul,add_zero];exact bad
    have lag := paid.2.2
    have pos : 0 < j.s.low/4 := div_pos (limits j.s).2.2.1 (by norm_num)
    exact (lt_add_of_pos_right v pos).not_ge (lag.trans
      ((add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr q) zero_le) _).trans
       (price.trans window.1)))
  · exact (tag.2.resolve_left (fun g => by simp [member] at g)).2

theorem descendMarginBound (tie : Tie j) (f : Gap15.funded j.s) (dry : j.clearBand o a b)
    (early : a+4*j.s.high ≤ u)
    (paid : j.priorCell o l ⟨x,v⟩) (tag : badge D dye (headAt j.r j.h ⟨x,v⟩))
    (span : radius j.r j.h ⟨x,v⟩ < k)
    (cap : (headAt j.r j.h ⟨x,v⟩).age.val+k ≤ Gap15.stopAt j.s)
    (price : l+(k:Time)*j.s.high+((j.s.process+1000000000000000*j.s.Q:ℕ):Time)*(j.s.low/4) ≤ u)
    (room : u+(k:Time)*(267*j.s.high) ≤ v) (hi : v ≤ b) :
    HomeMarginBound j o u b D dye := by
  induction k generalizing x v l with
  | zero => omega
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at room
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc,add_right_comm l] at price
    have start : l+j.s.high ≤ u := le_self_add.trans (le_self_add.trans price)
    by_cases m : (headAt j.r j.h ⟨x,v⟩).kind = .member
    · exact landedMarginBound tag (by omega) m paid ⟨le_self_add.trans (le_self_add.trans room),hi⟩
        ((add_le_add_left (le_self_add.trans le_self_add) _).trans price)
    obtain ⟨t,⟨lo,up⟩,y,h,rad,ageT,mark⟩ := step tie f dry (early.trans le_self_add)
      ⟨⟨paid.1,m,le_rfl⟩,paid,tag⟩ (by omega) hi (start.trans le_self_add) room
    exact ih h mark (by omega) (by omega) price lo (up.trans hi)

theorem toEarlyBound (tie : Tie j) (f : Gap15.funded j.s) (dry : j.clearBand o a b)
    (start : l ≤ a) (long : u+954*halfRead j.s ≤ v) (hi : v ≤ b)
    (tag : badge D dye (headAt j.r j.h ⟨x,v⟩))
    (paid : j.priorCell o l ⟨x,v⟩) (early : a+4*j.s.high ≤ u)
    (price : l+2*halfRead j.s+((j.s.process+1000000000000000*j.s.Q:ℕ):Time)*(j.s.low/4) ≤ u) :
    (headAt j.r j.h ⟨x,v⟩).age.val ≤ Gap15.stopAt j.s → HomeMarginBound j o u b D dye := by
  intro young
  have au : a ≤ u+534*halfRead j.s := (le_self_add.trans early).trans le_self_add
  obtain ⟨z,t,lo,up,h,mark,m⟩ := forcedYoungBound tie
    (show j.clearBand o (u+534*halfRead j.s) b from
      fun y h v l r => dry y h v (au.trans_lt l) r) (start.trans au)
    (by rw [add_assoc,←add_mul];norm_num;exact long) hi tag paid young
  rcases m with mem|cap
  · exact landedMarginBound mark mem.2 mem.1 h ⟨le_self_add.trans lo,up⟩
      ((add_le_add_left le_self_add _).trans price)
  refine descendMarginBound tie f dry early h mark (j.inside_radius h.1) cap ?_ ?_ up
  · convert price using 1; unfold halfRead; push_cast;ring
  · convert lo using 1; unfold halfRead; push_cast;ring


end
end Gacs.Paper.Frontier.Stage.PaidWing



namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gap15 Seventeen.Locus
open Stage WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {e : j.New}
  {a c t : Time} {o y : ℤ} {k i : ℕ} {d : Bool}

open Stage.WingLine
variable {x : ℤ} {u w : Time} {hue : Bool}

open Stage.PaidWing

theorem wakeVast (s : Level) (r : Lift21.wideEnough ≤ s.plan.R) :
    s.process+10000000000000000*s.Q ≤ s.U := by
  have pos : 0 < s.next.P := (lengths s.plan (s.n+1)).2.2.1
  have pay := Nat.mul_le_mul_right s.Q
    (((by decide : 10000000000000000 ≤ Lift21.wideEnough).trans r).trans (Nat.le_mul_of_pos_right _ pos))
  exact (Nat.add_le_add_left pay s.process).trans (le_self_add.trans le_self_add)

theorem wideMarginBound {s : Level} {r v : Time} {k : ℕ}
    (room : Lift21.wideEnough ≤ s.plan.R)
    (old : s.next.high ≤ v) (near : v ≤ w+10000000*halfRead s)
    (when₀ : r+267*s.high=w) (age₀ : s.U-1 ≤ k+(15000000*s.Q+801)) :
    ∃ l, priorPhase s l r k ∧
      l+2*halfRead s+((s.process+1000000000000000*s.Q:ℕ):Time)*(s.low/4)+9000000000000*halfRead s ≤ w ∧
      l+12000000000000*halfRead s ≤ w := by
  let n := (s.process+1000000000000000*s.Q)+100000000000000*s.Q
  have cap := wakeVast s room
  have q := (stages s).1
  have bound : n+1 ≤ k := by unfold n;omega
  have positive := (limits s).2.2.1
  have h := (limits s).2.2.2.1
  have lim := (limits s).2.2.2.2
  have tick : s.high ≤ halfRead s :=
    le_mul_of_one_le_left zero_le (by exact_mod_cast (show 1 ≤ s.Q by omega))
  have span : 200000000000000*halfRead s ≤ (s.U:Time)*s.high := by
    unfold halfRead;rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 200000000000000*s.Q ≤ s.U by omega)) zero_le
  have fit : (n:Time) * (s.low/4) ≤ r := by
    have upper := (clock_floor s).trans old
    have small : (n:Time)*(s.low/4) ≤ (s.U:Time)*s.high := by
      exact mul_le_mul (by exact_mod_cast (show n ≤ s.U by unfold n;omega))
        ((div_le_self zero_le (by norm_num)).trans h) zero_le zero_le
    rify at upper near when₀ small span tick positive h ⊢
    linarith only [upper,near,when₀,small,span,tick,positive,h]
  obtain ⟨l,eq⟩ := exists_add_of_le fit
  rw [add_comm] at eq
  refine ⟨l,?_,?_⟩
  · unfold priorPhase
    rw [eq,add_assoc,←one_mul (s.low/4)] -- use n+1 paid calls
    convert add_le_add_right (mul_le_mul_of_nonneg_right
      (show ((n+1:ℕ):Time) ≤ (k:Time) by exact_mod_cast bound)
      (show 0 ≤ s.low/4 from zero_le)) l using 1
    all_goals push_cast;ring
  have price : l+((s.process+1000000000000000*s.Q:ℕ):Time)*(s.low/4)+13000000000000*halfRead s ≤ w := by
    have mul := mul_le_mul_of_nonneg_left lim (show (0:Time) ≤ s.Q from zero_le)
    unfold n at eq
    push_cast at eq
    unfold halfRead
    have pr : (0:Time) ≤ s.Q*s.high := zero_le
    rify at eq mul when₀ positive h pr ⊢
    linarith only [eq,mul,when₀,positive,h,pr]
  constructor
  · rify at price ⊢;linarith only [price,NNReal.coe_nonneg (halfRead s)]
  have gap : 0 ≤ ((s.process+1000000000000000*s.Q:ℕ):Time)*(s.low/4) := zero_le
  rify at price gap ⊢;linarith only [price,gap,NNReal.coe_nonneg (halfRead s)]


theorem nearPriceBound (tie : Tie j) (x : ℤ) {z S : Time} {p₀ : ℤ}
    (site : i=j.s.Q/4 ∨ i=3*(j.s.Q/4))
    (safe : ∀ h, Tide.pocketAt j.s e.x i h → Quiet j.s j.L j.h h (e.a+10*j.s.high) e.v)
    (inside : 25*|x-Nineteen.place j.s e.x i| ≤ (j.s.next.B:ℤ))
    (ready : 10*j.s.high ≤ a) (date : w = a+4200*halfRead j.s)
    (last : w < e.v) (early : e.v ≤ a+reachSpan j.s)
    (qt : Quiet j.s j.L j.h x a e.v)
    (stock : Mature (atCell j.A ⟨x,w⟩) (15000000*j.s.Q))
    (home : Twelve.colony x (atCell j.A ⟨x,w⟩).toHead = e.x)
    (growth : (atCell j.A ⟨x,w⟩).kind = .growth d)
    (color₀ : (atCell j.A ⟨x,w⟩).color = e.read.2.1.core.val.color)
    (close : w < z+5000000000000*halfRead j.s)
    (strike : j.strike (Ten.shift e.x (!d) j.s.next.B) e.a w p₀ z)
    (bound : e.a ≤ S) (spend : S+j.s.next.high = e.v+9000000000000000000000*halfRead j.s) :
    ∃ T y, T ≤ w ∧ armSignal j e d T y ∧
      (j.clearBand (Ten.shift e.x (!d) j.s.next.B) S T ∨
        (z+500*halfRead j.s ≤ T ∧ j.s.process+1000000000000000*j.s.Q < (j.data y T).core.val.age.val ∧
          (j.data y T).core.val.age.val ≤ Gap15.stopAt j.s)) := by
  let o := Ten.shift e.x (!d) j.s.next.B
  have room := Assembly.receiver.room g
  have p := Damage.positive j.s
  have H := Span.wide j
  have bill := passage_room j.s room
  have early₀ : e.a+j.s.next.high < e.v := e.late
  have warm : 2*j.s.high ≤ a := by rify at ready p ⊢; linarith only [ready,p]
  have short : e.v ≤ w+10000000*halfRead j.s := by
    rw [show reachSpan j.s = 10000000*halfRead j.s by unfold reachSpan halfRead;ring] at early
    exact early.trans (add_le_add_left (le_self_add.trans date.ge) _)
  obtain ⟨r,eq⟩ := exists_add_of_le (show 267*j.s.high ≤ w by
    rify at date H p ready ⊢;linarith only [date,H,p,ready])
  rw [add_comm] at eq
  have seen : a+j.s.high < r := by
    rify at date H p eq ⊢;linarith only [date,H,p,eq]
  have q : Quiet j.s j.L j.h x a w := fun z dist t l h =>
    qt z dist t l (h.trans (add_le_add_left last.le _))
  obtain ⟨past,_,k,raw,color⟩ := prePay (j:=j) (g:=g) q warm seen eq.symm
    (last.le.trans early) stock growth
  obtain ⟨l,paid,after,lead⟩ := wideMarginBound (s:=j.s) (k:=j.s.U-1-(15000000*j.s.Q+801)) room (le_add_self.trans early₀.le) short eq.symm (by omega)
  have now : resident j.r j.h o ⟨x,r⟩ := by
    refine ⟨past.live,?_,?_⟩
    · change (atCell j.A ⟨x,r⟩).kind ≠ .germ; simp [k]
    · change x = o + (atCell j.A ⟨x,r⟩).addr.val*j.s.B
      have law := j.legal_read x w
      have loc := rawArm (s:=j.s) (q:=(atCell j.A ⟨x,w⟩).toHead) (d:=d) (z:=x) law growth
      change x = Ten.shift (Twelve.colony x (atCell j.A ⟨x,w⟩).toHead) (!d) j.s.next.B +
        (atCell j.A ⟨x,w⟩).addr.val*j.s.B at loc
      rw [raw];rw [home] at loc; exact loc
  have low₀ : j.s.U-1-(15000000*j.s.Q+801)+3 ≤ j.s.U := by
    have := vastEnd j.s room
    have := (stages j.s).1
    omega
  have old₀ : j.s.U-1-(15000000*j.s.Q+801) ≤ (headAt j.r j.h ⟨x,r⟩).age.val := Nat.sub_le_iff_le_add.mpr past.age
  have H₀ := Tide.large_half j
  have hi : z ≤ w+3*j.s.high := strike.2.2.1
  have long₀ : e.a+10*j.s.high+2*j.s.high+400*j.s.high ≤ z := by
    rify at H₀ p bill short close early₀ ⊢; linarith only [H₀,p,bill,short,close,early₀]
  obtain ⟨A,anchor⟩ := exists_add_of_le (le_add_self.trans long₀ : 400*j.s.high ≤ z)
  rw [add_comm] at anchor
  have far := le_of_add_le_add_right (long₀.trans_eq anchor)
  have start : A ≤ r := by rify at p hi anchor eq ⊢;linarith only [p,hi,anchor,eq]
  have low := (limits j.s).2.2.2.1
  have rb : r+j.s.low ≤ e.v := by
    rify at low eq last p ⊢;linarith only [low,eq,last,p]
  have time : z+2000*halfRead j.s ≤ A+((j.s.Q/100:ℕ):Time)*(1000000*j.s.low) := by
    have cost := Tide.stripPaid j
    rify at anchor cost ⊢;linarith only [anchor,cost]
  have warm₀ : 2*j.s.high ≤ e.a+10*j.s.high := by
    have n : 0 ≤ e.a := zero_le
    rify at p n ⊢;linarith only [p,n]
  have near : |o-e.x| ≤ (j.s.next.B:ℤ) := by cases d <;> simp [o,Ten.shift]
  have right : e.v ≤ e.a+2*j.s.next.high := e.soon
  have guard : j.protectedBand o e.a e.a w := by
    apply j.flank_watch e.wideAt near
    · rify at bill H₀ p ⊢;linarith only [bill,H₀,p]
    rify at bill right last H₀ p ⊢;linarith only [bill,right,last,H₀,p]
  have rw₀ : r ≤ w := le_self_add.trans eq.ge
  have centered : A ≤ w := start.trans rw₀
  have clearTo : ∀ t, t ≤ A+j.s.high → t ≤ w → j.clearBand o S t := by
    intro t edge tw m hm u hu ub bad
    have mark : j.strike o e.a w m u := ⟨hm,bound.trans_lt hu,
      ub.trans (add_le_add_left tw _),bad⟩
    have bound₀ := (j.near_hit guard strike mark).2.2
    rify at bound₀ edge ub anchor p ⊢;linarith only [bound₀,edge,ub,anchor,p]
  have cleanS : S+801*halfRead j.s ≤ A := by
    rify at spend bill short close anchor H₀ p ⊢;linarith only [spend,bill,short,close,anchor,H₀,p]
  have sign : rawAt j o x l r d e.read.2.1.core.val.color := by
    refine ⟨now,?_,k,color.trans color₀⟩
    unfold age;rw [zero_mul,add_zero]
    exact SteadyBirth.phase_old paid le_rfl old₀
  have fork := openFork (M:=801*halfRead j.s) tie (Ridge.Sprout.funds j) warm₀ far
    (fun h near => by
      have geo := Tide.stripPocket site inside safe near
      exact ⟨geo.1, fun t _ _ old => Tide.noMemberInside _ geo.2 old⟩)
    start rb time sign (fun y t at₁ edge tr sig wild => SteadyBirth.eased (Ridge.Sprout.funds j)
      (clearTo t edge (tr.trans rw₀)) sig.1 ⟨sig.2.2.2,.inl sig.2.2.1⟩ (SteadyBirth.phase_old paid tr le_rfl) low₀
      (by
        have : ¬(headAt j.r j.h ⟨y,t⟩).age.val < j.s.U-2 := fun z => wild (.inl z)
        omega) (cleanS.trans at₁) le_rfl)
  rcases fork with ⟨y,t,at₀,edge,tr,h,tag₀⟩ | ⟨t,post,tr,h,young⟩
  · have tw := tr.trans rw₀
    have clear := clearTo t edge tw
    obtain ⟨a₀,aEq⟩ := exists_add_of_le
      (le_add_self.trans lead : 12000000000000*halfRead j.s ≤ w)
    rw [add_comm] at aEq
    obtain ⟨u,uEq⟩ := exists_add_of_le (le_add_self.trans after :
      9000000000000*halfRead j.s ≤ w)
    rw [add_comm] at uEq
    have sa : S ≤ a₀ := by
      rify at aEq spend bill short H₀ p ⊢; linarith only [aEq,spend,bill,short,H₀,p]
    have strip : j.clearBand o a₀ t := fun m hm v hv hb => clear m hm v (sa.trans_lt hv) hb
    have between : a₀+4*j.s.high ≤ u := by
      rify at aEq uEq H₀ p ⊢;linarith only [aEq,uEq,H₀,p]
    have enough : WingLine.due j (u+534*halfRead j.s) < t := by
      unfold WingLine.due EarlyStrip.margin
      rw [show (splitSpan j.s:Time)*j.s.high = 2000000000000*halfRead j.s by
        unfold splitSpan halfRead;push_cast;ring]
      rify at close uEq anchor at₀ H₀ p ⊢;linarith only [close,uEq,anchor,at₀,H₀,p]
    have cheaper : l+2*halfRead j.s+((j.s.process+4*j.s.Q:ℕ):Time)*(j.s.low/4)+9000000000000*halfRead j.s ≤ w := by
      refine le_trans ?_ after
      exact add_le_add_left (add_le_add_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) zero_le) _) _
    obtain ⟨T,⟨lo,up⟩,Y,m⟩ := toMargin tie (Ridge.Sprout.funds j) strip
      (le_of_add_le_add_right (lead.trans aEq.le)) enough le_rfl
      (D:=d) (dye:=e.read.2.1.core.val.color)
      (x:=y) tag₀ h between (le_of_add_le_add_right (cheaper.trans uEq.le))
    refine ⟨T,Y,up.trans tw,⟨(up.trans tw).trans_lt last,?_,m⟩,
      .inl (fun m h v l b => clear m h v l (b.trans (add_le_add_left up _)))⟩
    rify at uEq lo short H₀ p ⊢;linarith only [uEq,lo,short,H₀,p]
  have left : e.a ≤ z+18*j.s.high := by
    have a₁ : e.a < z+3*j.s.high := strike.2.1
    rify at p a₁ ⊢;linarith only [p,a₁]
  have clear : j.clearBand o (z+18*j.s.high) w := by
    intro m hm u hu ub bad
    have mark : j.strike o e.a w m u := ⟨hm,left.trans_lt hu,ub,bad⟩
    have bound₀ := (j.near_hit guard strike mark).2.1
    rify at bound₀ hu ⊢;linarith only [bound₀,hu]
  have ls : l ≤ z+18*j.s.high := by
    rify at lead close H₀ p ⊢;linarith only [lead,close,H₀,p]
  have long : z+500*halfRead j.s+954*halfRead j.s ≤ t := by
    rify at post H₀ p ⊢;linarith only [post,H₀,p]
  have first : z+18*j.s.high+4*j.s.high ≤ z+500*halfRead j.s := by
    rify at H₀ p ⊢;linarith only [H₀,p]
  have pay : l+2*halfRead j.s+((j.s.process+1000000000000000*j.s.Q:ℕ):Time)*(j.s.low/4) ≤
      z+500*halfRead j.s := by
    rify at after close H₀ p ⊢;linarith only [after,close,H₀,p]
  obtain ⟨T,⟨lo,up⟩,Y,m⟩ := toEarlyBound tie (Ridge.Sprout.funds j) clear ls long
    (tr.trans rw₀) (D:=d) (dye:=e.read.2.1.core.val.color)
    (x:=x) ⟨h.2.2,.inl h.2.1⟩ h.1 first pay young
  rcases m with ⟨home₀,ripe,cap,ok⟩
  refine ⟨T,Y,up,⟨up.trans_lt last,?_,home₀,by omega,ok⟩,.inr ⟨lo,ripe,cap⟩⟩
  rify at close lo short H₀ p ⊢;linarith only [close,lo,short,H₀,p]

end
end Gacs.Paper.Frontier.Cradle.Glass
