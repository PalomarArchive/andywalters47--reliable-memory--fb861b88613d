module

public import Gacs.Paper.Frontier.HueInward

/-! §§16.4, 21.12. The pace of an arm which has no trace to its body. A blocked call is paid by the cell which blocks it, a new arm is paid by its
sender. So either the arm leads to a member by a trace of its color, or its age keeps up with time. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1200000
open WorkBand.Cycle.Shelter.Duet.FirstInk (Rope)
open Cradle.Splice (Tinted)
variable {p : Design} {e : ℝ} {j : Stage p e} {o x y : ℤ} {a b g t u v w m : Time} {n k : ℕ} {d : Bool}

/-- `running_step` with the contact at the read. -/
theorem running_near (act : Control.Follows (j.inputAt x u) (j.data x v))
    (old : eligible (Control.cells (j.inputAt x u)).center (noSplitWait (Control.cells (j.inputAt x u))))
    (now : resident j.r j.h o ⟨x,v⟩) :
    resident j.r j.h o ⟨x,u⟩ ∧ radius j.r j.h ⟨x,v⟩ = radius j.r j.h ⟨x,u⟩ ∧
    ((age j.r j.h ⟨x,v⟩ 0 = age j.r j.h ⟨x,u⟩ 0 ∧ j.calls x v + 1 ≤ j.calls x u) ∨
     (age j.r j.h ⟨x,u⟩ 0+1 = age j.r j.h ⟨x,v⟩ 0 ∧ j.calls x v ≤ p₁) ∨
     (age j.r j.h ⟨x,v⟩ 0 = age j.r j.h ⟨x,u⟩ 0 ∧ j.calls x v ≤ Seventeen.pause ∧
       ∃ c, (j.inputAt x u).adjacent c = true ∧ resident j.r j.h o ⟨Ten.shift x c j.M.B,u⟩ ∧
        DelayLink j.r j.h ⟨Ten.shift x c j.M.B,u⟩ ⟨x,u⟩ 0 0)) := by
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
      age j.r j.h ⟨x,v⟩ 0 = age j.r j.h ⟨x,u⟩ 0 :=
    congrArg (fun t : Age j.s => t.val + 0*j.s.U) (a'.symm.trans c)
  rcases march_cases (Control.cells w) w.center.2.marchWait cold high with
    ⟨s,c⟩|⟨s,c⟩|⟨s,c,b,on,pair,stop⟩
  · exact .inl ⟨level s,by unfold calls;rw [← n'];exact c⟩
  · refine .inr (.inl ⟨?_,by unfold calls;rw [← n'];exact c⟩)
    change (Control.cells w).center.age.val + 0*j.s.U+1 = (j.data x v).repair.age.val + 0*j.s.U
    rw [← a',show q.1.age.val = _ from s,add_right_comm]
  refine .inr (.inr ⟨level s,by unfold calls;rw [← n'];exact c,b,on,?_,?_⟩)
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
  exact wait_link (dir:=b) was.2.1 work old.2.2.2.1 l pair stop 0

/-- The account of one cell. -/
def account (j : Stage p e) (d : Bool) (o : ℤ) (g t : Time) (x : ℤ) (v : Time) (n : ℕ) : Prop :=
  j.rooted d o x g v ∨ splitBalance j.r j.h t ⟨x,v⟩ n

/-- The account goes from one switch of a cell to the next one. -/
theorem account_call (up : j.s.n ≠ 0) (ga : g ≤ a) (dry : j.clearBand o a b) (clean : j.cleanFor o b)
    (late : EarlyStrip.margin j a < v) (hi : v ≤ b)
    (stamp : switch j.h x w) (st : Seven.nextSwitch j.h x w v) (lag : v ≤ w+j.s.high)
    (start : w ≤ u) (wait : u+j.s.low/4 ≤ v) (near : v ≤ u+j.s.high)
    (act : Control.Follows (j.inputAt x u) (j.data x v))
    (now : j.priorCell o a ⟨x,v⟩) (ink : j.hue (j.h x v) = d)
    (price : j.priorCell o a ⟨x,w⟩ → j.hue (j.h x w) = d → j.account d o g t x w (j.calls x w))
    (read : ∀ y, j.priorCell o a ⟨y,u⟩ → j.hue (j.h y u) = d → j.account d o g t y u 0) :
    j.account d o g t x v (j.calls x v) := by
  have deep := EarlyStrip.deep late
  have old := EarlyStrip.old late lag
  have begun : a ≤ w := le_self_add.trans old.le
  have wv := st.1.le
  have limit := wv.trans hi
  have pos : 0 < j.s.low := (limits j.s).2.2.1
  have early : u < v := (lt_add_of_pos_right _ (by positivity : 0 < j.s.low/4)).trans_le wait
  by_cases mem : (headAt j.r j.h ⟨x,v⟩).kind = .member
  · exact .inl (.here (ga.trans (begun.trans wv)) now.1 mem ink)
  have here := (j.late_prior dry deep hi now.1 st).1
  have flat (q : Time) (wq : w ≤ q) (qv : q < v) : j.h x q = j.h x w := throughout j.ground.regular.right st wq qv
  have held := strandOn up (fun q h => clean x v now.1 q (h.trans hi)) (m:=w) (fun q h => by
    rcases h.2.eq_or_lt with e|l
    · rw [e]; exact livesOn now.1
    change j.M.L.present (j.h x q)
    rw [flat q h.1 l]
    exact here) ink (onGrid now.1)
  have inkW : j.hue (j.h x w) = d := (held w ⟨le_rfl,wv⟩).1.1.2
  have inkU : j.hue (j.h x u) = d := (held u ⟨start,early.le⟩).1.1.2
  have heldU : ∀ q ∈ Set.Icc u v, Rope j d o x q := fun q h => held q ⟨start.trans h.1,h.2⟩
  -- the account of a neighbor which stood beside x at the read
  have side {c : Bool} (ad : (j.inputAt x u).adjacent c = true) (other : resident j.r j.h o ⟨Ten.shift x c j.M.B,u⟩)
      (kind : calm (headAt j.r j.h ⟨Ten.shift x c j.M.B,u⟩)) (edge : DelayLink j.r j.h ⟨Ten.shift x c j.M.B,u⟩ ⟨x,v⟩ 0 0)
      (short : j.calls x v ≤ Seventeen.pause) : j.account d o g t x v (j.calls x v) := by
    have was : j.priorCell o a ⟨Ten.shift x c j.M.B,u⟩ := ⟨other,kind,now.2.2.move wait (by
      rcases edge.2 with ⟨e,_⟩|⟨e,_⟩ <;> omega)⟩
    rcases read _ was ((nearby_hue up ad).symm.trans inkU) with R|B
    · exact .inl (R.hop early.le heldU)
    exact .inr (B.blocked near edge (j.inside_radius now.1) short)
  rcases (j.arm_back dry deep hi now.1 mem stamp st).2 with was|⟨off,_⟩
  · have cold := j.cold_arm dry ((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans_lt old) limit was.1 was.2.1
    have young := now.2.1.resolve_right mem
    have kind : calm (headAt j.r j.h ⟨x,w⟩) := .inl (was.2.2.trans_lt young)
    have P := j.old_read st start wait act now was.1 kind cold
    have less : (headAt j.r j.h ⟨x,w⟩).age.val < j.s.U-1 := early_of_calm (was.2.2.trans_lt young)
    obtain ⟨head,count,ag,rad⟩ := j.data_eq (flat u start early) 0
    have valid : eligible (headAt j.r j.h ⟨x,u⟩) (noSplitWait (Control.cells (j.inputAt x u))) := by
      rw [head]
      exact ⟨P.1.1,cold,.inl (j.prior_age P begun),less,P.2.1⟩
    obtain ⟨_,stay,kind'⟩ := running_near act valid now.1
    have dist := stay.trans rad
    rcases kind' with ⟨same,c⟩|⟨next,c⟩|⟨same,c,z,ad,place,line⟩
    · rcases price P inkW with R|B
      · exact .inl (R.stay wv held)
      refine .inr (B.count lag (same.trans ag) dist ?_)
      rw [cutCalls_young _ (early_of_calm young),cutCalls_young _ less]
      exact c.trans_eq count
    · rcases price P inkW with R|B
      · exact .inl (R.stay wv held)
      rw [ag] at next
      exact .inr (B.tick lag (march_range _).1 next dist c)
    refine side ad place (j.calm_link place valid.2.2.2 line) ?_ c
    unfold DelayLink at line ⊢
    rw [same,stay]
    exact line
  have sleep : (j.data x u).kind = .latent := by
    change (j.cell (j.h x u)).2.kind = _
    rw [flat u start early]
    exact by_contradiction fun n => off ⟨(p.present j.n _).mp here,n⟩
  have young := now.2.1.resolve_right mem
  obtain ⟨c,ad,res,loc,same,rad⟩ := arm_issuer_near act sleep now.1 mem
  have short : j.calls x v ≤ Seventeen.pause := (first_phase act sleep now.1.1 now.1.2.1 mem).1.le
  exact side ad res (.inl (by rw [same]; exact young)) ⟨loc,.inl ⟨by unfold age; rw [same],rad⟩⟩ short

/-- What must be known in the first 2820 upper dwells. -/
def opened (j : Stage p e) (d : Bool) (o : ℤ) (g a b t : Time) :=
  ∀ x v, a ≤ v → v ≤ EarlyStrip.margin j a → v ≤ b → j.priorCell o a ⟨x,v⟩ → j.hue (j.h x v) = d →
    j.account d o g t x v (j.calls x v)

theorem account_read (up : j.s.n ≠ 0) (dry : j.clearBand o a b) (clean : j.cleanFor o b) (base : opened j d o g a b t)
    (lo : a ≤ v) (hi : v ≤ b) (now : j.priorCell o a ⟨x,v⟩) (ink : j.hue (j.h x v) = d)
    (seen : ∀ w, a ≤ w → w ≤ v → switch j.h x w → j.priorCell o a ⟨x,w⟩ → j.hue (j.h x w) = d →
      j.account d o g t x w (j.calls x w)) : j.account d o g t x v 0 := by
  by_cases h : v ≤ EarlyStrip.margin j a
  · exact (base x v lo h hi now ink).imp_right fun B => B.at_read le_self_add (march_range _).1 rfl rfl
  have early := EarlyStrip.deep (lt_of_not_ge h)
  have gap : a+2*j.s.high < v := lt_of_not_ge early
  rw [two_mul,← add_assoc] at gap
  obtain ⟨_,lt,rem,stamp⟩ := Gap15.recent_live j.ground
    (j.clear_view dry _ _ early hi now.1) now.1.1 (le_add_self.trans gap.le)
  obtain ⟨s,sv,sw,eq,last⟩ := Thirteen.latest j.ground.regular.right j.ground.regular.finite x v
  have near : v < s+j.s.high := rem.trans_le (add_le_add_left (last _ lt stamp) _)
  have paid := seen s (le_self_add.trans (le_of_add_le_add_right (gap.le.trans near.le))) sv sw
  obtain ⟨same,_,level,rad⟩ := j.data_eq eq 0
  have before : j.priorCell o a ⟨x,s⟩ := by
    refine ⟨?_,?_,now.2.2.prev sv level⟩
    · simpa only [resident,same] using now.1
    rw [← same]
    exact now.2.1
  rcases paid before ((congrArg j.hue eq).symm.trans ink) with R|B
  · refine .inl (R.stay sv (strandOn up (fun q h => clean x v now.1 q (h.trans hi)) (fun q h => ?_) ink (onGrid now.1)))
    change j.M.L.present (j.h x q)
    rw [still_since last h.1 h.2]
    exact livesOn now.1
  exact .inr (B.at_read near.le (march_range _).1 level.symm rad.symm)

theorem account_all (up : j.s.n ≠ 0) (ga : g ≤ a) (dry : j.clearBand o a b) (clean : j.cleanFor o b) (base : opened j d o g a b t)
    (lo : a ≤ v) (hi : v ≤ b) (sw : switch j.h x v) (now : j.priorCell o a ⟨x,v⟩) (ink : j.hue (j.h x v) = d) :
    j.account d o g t x v (j.calls x v) := by
  obtain ⟨n,rfl⟩ := switches_integer j.gridline sw
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    rcases le_or_gt (n:Time) (EarlyStrip.margin j a) with small|late
    · exact base x n lo small hi now ink
    have pos : (0:Time) < n := zero_le.trans_lt late
    obtain ⟨w,stamp,next,_⟩ := Thirteen.prior j.ground.regular.finite pos sw
    obtain ⟨here,lag,paid⟩ := j.late_prior dry (EarlyStrip.deep late) hi now.1 next
    obtain ⟨_,safe⟩ := j.clear_view dry _ _ (EarlyStrip.deep late) hi now.1 n le_rfl
      (lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered))
    obtain ⟨u,wu,un,lim,_,hit⟩ := observation j.ground.tests j.ground.regular.right
      j.ground.regular.finite stamp next here safe
    have early : u < n := (lt_add_of_pos_right _ (by
      have := j.M.P.pos; positivity : 0 < j.M.P.lower/4)).trans_le un
    have before : a ≤ w := le_self_add.trans paid.le
    have prev (y : ℤ) (m : Time) (first : a ≤ m) (short : m < n) (h : switch j.h y m) (p : j.priorCell o a ⟨y,m⟩)
        (i : j.hue (j.h y m) = d) : j.account d o g t y m (j.calls y m) := by
      obtain ⟨l,rfl⟩ := switches_integer j.gridline h
      exact ih l (by exact_mod_cast short) first (short.le.trans hi) h p i
    exact account_call up ga dry clean late hi stamp next lag wu.le un lim.le (j.physical _ _ _ hit) now ink
      (prev x w before next.1 stamp) fun y p i => account_read up dry clean base (before.trans wu.le) (early.le.trans hi) p i
        fun m l h => prev y m l (h.trans_lt early)

/-- An arm of color d which has no trace to a member of its body has an age which keeps up with time. -/
theorem account_bound (up : j.s.n ≠ 0) (ga : g ≤ a) (dry : j.clearBand o a b) (clean : j.cleanFor o b) (base : opened j d o g a b t)
    (lo : a ≤ v) (hi : v ≤ b) (now : j.priorCell o a ⟨x,v⟩) (ink : j.hue (j.h x v) = d) :
    j.rooted d o x g v ∨ v+(((j.s.U-(headAt j.r j.h ⟨x,v⟩).age.val)*134:ℕ):Time)*j.s.high ≤ t := by
  refine (account_read up dry clean base lo hi now ink fun w l h s => account_all up ga dry clean base l (h.trans hi) s).imp_right fun B => ?_
  refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) zero_le) _) B
  unfold splitReserve age
  simp only [zero_mul,add_zero]
  exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)

#print axioms account_bound
end
end Gacs.Paper.Frontier.Stage
