module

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

structure TightFree (d hue : Bool) (j : Stage p e) (o : ℤ) (l a b : Time) : Prop where
  tie : Tie j
  dry : j.clearBand o a b
  early : l ≤ a
  no : ¬event d hue j o l a b

variable (r : TightFree d hue j o l a b)
include r

def tightDue (j : Stage p e) (a : Time) :=
  EarlyStrip.margin j a+(((j.s.U-Gap15.stopAt j.s)*134+403*j.s.Q:ℕ):Time)*j.s.high

theorem TightFree.base (x : ℤ) (v : Time) (lo : a ≤ v)
    (hi : v ≤ EarlyStrip.margin j a) (last : v ≤ b)
    (tag : badge d hue (headAt j.r j.h ⟨x,v⟩))
    (now : j.priorCell o l ⟨x,v⟩) :
    splitBalance j.r j.h (tightDue j a) ⟨x,v⟩ (j.calls x v) := by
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

theorem TightFree.prior_call (late : EarlyStrip.margin j a < v) (hi : v ≤ b)
    (stamp : switch j.h x w)
    (st : Seven.nextSwitch j.h x w v) (lag : v ≤ w+j.s.high)
    (start : w ≤ u) (wait : u+j.s.low/4 ≤ v) (near : v ≤ u+j.s.high)
    (act : Control.Follows (j.inputAt x u) (j.data x v))
    (tag : badge d hue (headAt j.r j.h ⟨x,v⟩))
    (now : j.priorCell o l ⟨x,v⟩)
    (price : badge d hue (headAt j.r j.h ⟨x,w⟩) → j.priorCell o l ⟨x,w⟩ → splitBalance j.r j.h (tightDue j a) ⟨x,w⟩ (j.calls x w))
    (read : ∀ y, badge d hue (headAt j.r j.h ⟨y,u⟩) → j.priorCell o l ⟨y,u⟩ → splitBalance j.r j.h (tightDue j a) ⟨y,u⟩ 0) :
    splitBalance j.r j.h (tightDue j a) ⟨x,v⟩ (j.calls x v) := by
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

theorem TightFree.consult
    (lo : a ≤ v) (hi : v ≤ b) (tag : badge d hue (headAt j.r j.h ⟨x,v⟩))
    (now : j.priorCell o l ⟨x,v⟩)
    (seen : ∀ w, a ≤ w → w ≤ v → switch j.h x w →
      badge d hue (headAt j.r j.h ⟨x,w⟩) → j.priorCell o l ⟨x,w⟩ → splitBalance j.r j.h (tightDue j a) ⟨x,w⟩ (j.calls x w)) :
    splitBalance j.r j.h (tightDue j a) ⟨x,v⟩ 0 := by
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


theorem TightFree.carry
    (lo : a ≤ v) (hi : v ≤ b) (sw : switch j.h x v) (tag : badge d hue (headAt j.r j.h ⟨x,v⟩))
    (now : j.priorCell o l ⟨x,v⟩) :
    splitBalance j.r j.h (tightDue j a) ⟨x,v⟩ (j.calls x v) := by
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
        (h : switch j.h y m) (col : badge d hue (headAt j.r j.h ⟨y,m⟩)) (p : j.priorCell o l ⟨y,m⟩) : splitBalance j.r j.h (tightDue j a) ⟨y,m⟩ (j.calls y m) := by
      obtain ⟨l,rfl⟩ := switches_integer j.gridline h
      exact ih l (by exact_mod_cast short) first (short.le.trans hi) h col p
    have near (y : ℤ) (col : badge d hue (headAt j.r j.h ⟨y,u⟩)) (p : j.priorCell o l ⟨y,u⟩) : splitBalance j.r j.h (tightDue j a) ⟨y,u⟩ 0 :=
      r.consult (before.trans wu.le) (early.le.trans hi) col p
        (fun m l h => prev y m l (h.trans_lt early))
    have act := j.physical _ _ _ hit
    exact r.prior_call late hi stamp next lag wu.le un lim.le act tag now
      (prev x w before next.1 stamp) near


omit r in
theorem forcedYoung (tie : Tie j) (dry : j.clearBand o a b) (start : l ≤ a)
    (long : a+420*halfRead j.s ≤ v)
    (hi : v ≤ b) (tag : badge d hue (headAt j.r j.h ⟨x,v⟩))
    (now : j.priorCell o l ⟨x,v⟩)
    (young : (headAt j.r j.h ⟨x,v⟩).age.val ≤ Gap15.stopAt j.s) :
    event d hue j o l a b := by
  by_contra bad
  have r : TightFree d hue j o l a b := ⟨tie,dry,start,bad⟩
  have lo : a ≤ v := le_self_add.trans long
  have paid := r.consult lo hi tag now (fun _ l h => r.carry l (h.trans hi))
  let y := ((j.s.U-Gap15.stopAt j.s)*134:ℕ)
  have price : v+(y:Time)*j.s.high ≤ tightDue j a := by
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

theorem toEarly (tie : Tie j) (f : Gap15.funded j.s) (dry : j.clearBand o a b)
    (start : l ≤ a) (long : u+954*halfRead j.s ≤ v) (hi : v ≤ b)
    (tag : badge D dye (headAt j.r j.h ⟨x,v⟩))
    (paid : j.priorCell o l ⟨x,v⟩) (early : a+4*j.s.high ≤ u)
    (price : l+2*halfRead j.s+((j.s.process+4*j.s.Q:ℕ):Time)*(j.s.low/4) ≤ u) :
    (headAt j.r j.h ⟨x,v⟩).age.val ≤ Gap15.stopAt j.s → HomeMargin j o u b D dye := by
  intro young
  have au : a ≤ u+534*halfRead j.s := (le_self_add.trans early).trans le_self_add
  obtain ⟨z,t,lo,up,h,mark,m⟩ := forcedYoung tie
    (show j.clearBand o (u+534*halfRead j.s) b from
      fun y h v l r => dry y h v (au.trans_lt l) r) (start.trans au)
    (by rw [add_assoc,←add_mul];norm_num;exact long) hi tag paid young
  rcases m with mem|cap
  · exact landedMargin mark mem h ⟨le_self_add.trans lo,up⟩
      ((add_le_add_left le_self_add _).trans price)
  refine descendMargin tie f dry early h mark (j.inside_radius h.1) cap ?_ ?_ up
  · convert price using 1; unfold halfRead; push_cast;ring
  · convert lo using 1; unfold halfRead; push_cast;ring


end
end Gacs.Paper.Frontier.Stage.PaidWing
