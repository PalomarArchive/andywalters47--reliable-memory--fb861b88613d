module

public import Estuary23.PacedWing23

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.WingLine
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal Control
noncomputable section
set_option maxRecDepth 3200
set_option maxHeartbeats 1300000
variable {p : Design} {e : ℝ} {j : Stage p e}
  {o x y : ℤ} {a b t w v z u l A F : Time} {d hue : Bool} {s : Level}

def signAt (j : Stage p e) (o x : ℤ) (l t : Time) (d hue : Bool) :=
  j.priorCell o l ⟨x,t⟩ ∧ (headAt j.r j.h ⟨x,t⟩).kind = .growth d ∧
    (headAt j.r j.h ⟨x,t⟩).color = hue

def ignites (j : Stage p e) (x : ℤ) (v : Time) :=
  ∃ t u, switch j.h x t ∧ Seven.nextSwitch j.h x t v ∧
    (j.data x t).kind = .latent ∧ Control.Follows (j.inputAt x u) (j.data x v) ∧
    j.h x u = j.h x t ∧ u+j.s.low/4 ≤ v ∧ v ≤ u+j.s.high

private theorem launchTrace (q : Quiet j.s j.L j.h x a b) (ready : 2*j.s.high ≤ a)
    (far : a+2*j.s.high ≤ A) (start : A ≤ v) (end₀ : v ≤ b)
    (h : signAt j o x l v d hue) :
    ∃ w, A ≤ w ∧ w ≤ v ∧ signAt j o x l w d hue ∧
      (w ≤ A+j.s.high ∨ (A+j.s.high < w ∧ ignites j x w)) := by
  have held {u r : Time} (k : signAt j o x l r d hue) (le : u ≤ r)
      (eq : j.h x u = j.h x r) : signAt j o x l u d hue := by
    have hd := (j.data_eq eq 0).1
    refine ⟨⟨?_,?_,k.1.2.2.prev le (j.data_eq eq 0).2.2.1.symm⟩,?_⟩
    · simpa only [resident,hd] using k.1.1
    · rw [hd];exact k.1.2.1
    rw [hd];exact k.2
  suffices step : ∀ t, A ≤ t → t ≤ v → switch j.h x t → signAt j o x l t d hue →
      ∃ w, A ≤ w ∧ w ≤ v ∧ signAt j o x l w d hue ∧
        (w ≤ A+j.s.high ∨ (A+j.s.high < w ∧ ignites j x w)) by
    obtain ⟨t,tv,sw,eq,last⟩ := Thirteen.latest j.ground.regular.right j.ground.regular.finite x v
    rcases le_total A t with ok|old
    · exact step t ok tv sw (held h tv eq.symm)
    have same : j.h x A = j.h x v := by
      by_contra bad
      obtain ⟨r,ar,rv,rs⟩ := change_between j.ground.regular.right start (Ne.symm bad)
      exact ar.not_ge ((last r rv rs).trans old)
    exact ⟨A,le_rfl,start,held h start same,.inl le_self_add⟩
  intro t at₀ tv sw sig
  obtain ⟨n,rfl⟩ := switches_integer j.gridline sw
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases le_or_gt (n:Time) (A+j.s.high) with cheap|late
    · exact ⟨_,at₀,tv,sig,.inl cheap⟩
    have gg := (j.quiet_test q ready (x:=x) (by simp)
      ((le_self_add.trans (far.trans (le_self_add.trans_lt late).le)).trans_lt
        (lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered))) (tv.trans end₀)).2
    have live := sig.1.1.1
    have away : (j.data x n).kind ≠ .member := sig.2.1.trans_ne (by simp)
    have on : j.present x n := (p.present j.n _).mpr live.1
    have dead : ¬ Control.firstRead (j.data x n) := fun r => live.2 r.1
    obtain ⟨t,st,nt,_⟩ := Thirteen.prior j.ground.regular.finite
      (zero_le.trans_lt late) sw
    have prev : j.present x t := by
      by_contra empty
      have birth : Ten.birth j.M.L j.h x n :=
        ⟨on,j.h x t,⟨t,nt.1, fun _ l h => throughout j.ground.regular.right nt l.le h⟩,empty⟩
      exact dead (initialized (late_valid (le_add_self.trans_lt late) gg birth) birth)
    have up : (n:Time) ≤ t+j.s.high := Fourteen.upper j.ground.tests nt prev
      (arm_self _ gg) j.ground.regular.right
    have ok : A ≤ t := le_of_add_le_add_right (late.le.trans up)
    obtain ⟨u,tu,lag,near,eq,act⟩ := Fourteen.observation j.ok.2
      j.ground.regular.right j.ground.regular.finite st nt prev gg
    have step : Control.Follows (j.inputAt x u) (j.data x n) := j.physical _ _ _ act
    change j.h x u = j.h x t at eq
    by_cases silent : (j.data x t).kind = .latent
    · exact ⟨_,at₀,tv,sig,.inr ⟨late,t,u,st,nt,silent,step,eq,lag,near.le⟩⟩
    have earlier : (j.inputAt x u).center.2.kind.live := by
      change (j.cell (j.h x u)).2.kind.live
      rw [eq];exact ⟨(p.present j.n _).mp prev,silent⟩
    have tag : badge d hue (headAt j.r j.h ⟨x,u⟩) :=
      WingLine.older step earlier ⟨sig.2.2,.inl sig.2.1⟩ away
    obtain ⟨kind,addr,nondec⟩ := arm_forward step earlier live away
    have changeAge :
        (headAt j.r j.h ⟨x,n⟩).age.val ≤ (headAt j.r j.h ⟨x,u⟩).age.val+1 := by
      obtain ⟨_,_,_,ageEq⟩ := arm_motion step earlier live away
      change (j.data x n).repair.age.val ≤ (Control.cells (j.inputAt x u)).center.age.val+1
      rw [←ageEq,Control.movement,Control.marchStep]
      dsimp only
      split
      · rename_i h
        rw [(plus_age h.2.2.1).1]
      exact Nat.le_succ _
    change (headAt j.r j.h ⟨x,u⟩).kind = (headAt j.r j.h ⟨x,n⟩).kind at kind
    change (headAt j.r j.h ⟨x,u⟩).addr = (headAt j.r j.h ⟨x,n⟩).addr at addr
    change (headAt j.r j.h ⟨x,u⟩).age.val ≤ (headAt j.r j.h ⟨x,n⟩).age.val at nondec
    have back : signAt j o x l u d hue := by
      refine ⟨⟨?_,.inl (nondec.trans_lt (sig.1.2.1.resolve_right away)),
        sig.1.2.2.move lag ?_⟩,kind.trans sig.2.1,tag.1⟩
      · simpa only [resident,kind,addr] using sig.1.1
      simp only [age,zero_mul,add_zero]; exact changeAge
    obtain ⟨m,rfl⟩ := switches_integer j.gridline st
    exact ih m (by exact_mod_cast nt.1) ok (nt.1.le.trans tv) st (held back tu.le eq.symm)

private theorem grant (tie : Tie j) (f : Gap15.funded j.s)
    (sig : signAt j o x l v d hue) (act : Control.Follows (j.inputAt x u) (j.data x v))
    (lag : u+j.s.low/4 ≤ v) (silent : (j.data x u).kind = .latent) :
    let y := Ten.shift x (!d) j.M.B
    (headAt j.r j.h ⟨x,v⟩).age.val ≤ Gap15.stopAt j.s ∧
    j.priorCell o l ⟨y,u⟩ ∧ badge d hue (headAt j.r j.h ⟨y,u⟩) := by
  have now := sig.1.1
  have out : (j.data x v).kind ≠ .member := sig.2.1.trans_ne (by simp)
  obtain ⟨b,c,i,rule,_,ad,eq,fit,child⟩ := act.nongerm silent now.1 now.2.1
  have zz : (j.data x v).kind = c := congrArg (fun y : Cell j.s => y.kind) child
  obtain ⟨g,kind,pay⟩ := rule.2.2.resolve_left (fun h => out (zz.trans h.1))
  have raw : Kind.growth d = Fourteen.ext g (!b) := sig.2.1.symm.trans (zz.trans kind)
  have side : (!d) = b := by
    cases g
    · exact False.elim (Kind.noConfusion (show Kind.growth d = .channel (!b) from raw))
    rw [Kind.growth.inj (show Kind.growth d = .growth (!b) from raw),Bool.not_not]
  dsimp only
  rw [side]
  let y := Ten.shift x b j.M.B
  have see := (animate_iff _ _).mp ad
  have adj : (j.inputAt x u).adjacent b = true := see.2.2
  have read : ((Control.front (j.inputAt x u)).side b).toCell = headAt j.r j.h ⟨y,u⟩ :=
    congrArg (fun z => z.repair.toCell) (nearby adj).2
  have sib := animation (Control.front (j.inputAt x u)).center.toCell _ b eq fit
  rw [← child,read] at sib
  let Z := headAt j.r j.h ⟨y,u⟩
  let C := headAt j.r j.h ⟨x,v⟩
  have link : Z.addr.val = C.addr.val + sign b := by
    change (headAt j.r j.h ⟨y,u⟩).addr.val = (j.data x v).repair.toCell.addr.val + sign b
    rw [← read,child];exact eq
  have loc : y = x+sign b*j.s.B := by
    change Ten.shift x b j.s.B = _
    cases b <;> simp [Ten.shift,sign,sub_eq_add_neg]
  have same : Z.age = C.age := sib.2.1.symm
  have gap := pay.cap f
  rw [Bool.not_not] at gap
  have high : C.age.val < j.s.U-1 := early_of_calm (sig.1.2.1.resolve_right out)
  have holds := sib.1.2.2.1.resolve_right (fun cut => by
    have a := congrArg Fin.val same
    rcases cut.crossing with h|h
    · exact high.ne (a.symm.trans h.2.2)
    exact high.ne h.2.2)
  refine ⟨?_,⟨?_,.inl (same.symm ▸ sig.1.2.1.resolve_right out),sig.1.2.2.move lag ?_⟩,
    touch tie b sib.1 holds out ⟨sig.2.2,.inl sig.2.1⟩⟩
  · change C.age.val ≤ _
    rw [←same];unfold Z;rw [←read];exact gap
  · refine ⟨sib.1.2.1,?_,?_⟩
    · intro bad
      apply now.2.1
      apply zz.trans
      exact fit.2.2.1.mpr (by rwa [read])
    change y = o+Z.addr.val*j.s.B
    rw [link,add_mul,← add_assoc,← show x = o + C.addr.val * j.s.B from now.2.2,loc]
  · simp only [age,zero_mul,add_zero]
    change C.age.val ≤ Z.age.val+1
    rw [same];omega

/-- The middle interval cannot absorb the color witness. Either the
same growth line with the same owner and hue meets the early edge,
or its own pitch was activated late enough to use the young-age clock. -/
theorem pacedFork (tie : Tie j) (f : Gap15.funded j.s)
    {c : ℤ} {N : ℕ} {r : Time}
    (ready : 2*j.s.high ≤ a) (far : a+2*j.s.high ≤ A)
    (strip : ∀ x, |x-c| ≤ (N:ℤ)*j.s.B → Quiet j.s j.L j.h x a b ∧
      ∀ t, A ≤ t → t ≤ r → j.priorCell o l ⟨x,t⟩ →
        (headAt j.r j.h ⟨x,t⟩).kind ≠ .member)
    (start : A ≤ r) (end₀ : r+j.s.low ≤ b)
    (time : F ≤ A+(N:Time)*(1000000*j.s.low))
    (sig : signAt j o c l r d hue) :
    (∃ x w, A ≤ w ∧ w ≤ A+j.s.high ∧ w ≤ r ∧ signAt j o x l w d hue) ∨
      ∃ w, F ≤ w ∧ w ≤ r ∧ signAt j o c l w d hue ∧
        (headAt j.r j.h ⟨c,w⟩).age.val ≤ Gap15.stopAt j.s := by
  have rb : r ≤ b := le_self_add.trans end₀
  have center : |c-c| ≤ (N:ℤ)*j.s.B := by simp;positivity
  obtain ⟨v,lo,hi,h,alt⟩ := launchTrace (strip c center).1 ready far start rb sig
  rcases alt with done|⟨late,fire⟩
  · exact .inl ⟨c,v,lo,done,hi,h⟩
  rcases le_or_gt F v with after|within
  · obtain ⟨t,u,_,_,lat,act,eq,lag,_⟩ := fire
    have silent : (j.data c u).kind = .latent := by unfold data;rw [eq];exact lat
    exact .inr ⟨v,after,hi,h,(grant tie f h act lag silent).1⟩
  left
  suffices aux : ∀ (n : ℕ) (x : ℤ) (V : Time),
      |x-c| + (n:ℤ)*j.s.B ≤ (N:ℤ)*j.s.B →
      A+j.s.high < V → V ≤ r → V < A+(n:Time)*(1000000*j.s.low) →
      signAt j o x l V d hue → ignites j x V →
      ∃ x w, A ≤ w ∧ w ≤ A+j.s.high ∧ w ≤ r ∧ signAt j o x l w d hue by
    exact aux N c v (by simp) late hi (within.trans_le time) h fire
  intro n
  induction n with
  | zero =>
    intro x V _ after _ under
    simp only [Nat.cast_zero,zero_mul,add_zero] at under
    exact ((le_self_add.trans_lt after).not_ge under.le).elim
  | succ n ih =>
    rintro x V dist after Vr under high ⟨t,u,xt,nt,lat,act,eq,lag,near⟩
    have silent : (j.data x u).kind = .latent := by unfold data;rw [eq];exact lat
    let y := Ten.shift x (!d) j.M.B
    obtain ⟨_,owner,flag⟩ := grant tie f high act lag silent
    have span : |y-x| = (j.s.B:ℤ) := by
      change |Ten.shift x (!d) j.M.B-x| = (j.M.B:ℤ)
      cases d <;> simp [Ten.shift]
    rw [Nat.cast_succ,add_mul,one_mul] at dist
    have stretch := abs_sub_le y x c
    have cost : 0 ≤ (n:ℤ)*j.s.B := by positivity
    have left : |x-c| ≤ (N:ℤ)*j.s.B := by omega
    have right : |y-c| + (n:ℤ)*j.s.B ≤ (N:ℤ)*j.s.B := by omega
    obtain ⟨qy,interior⟩ := strip y (by omega)
    have ur : u ≤ r := le_self_add.trans (lag.trans Vr)
    have au : A ≤ u := le_of_add_le_add_right (after.le.trans near)
    have arm := flag.2.resolve_right (fun g => interior u au ur owner g.1)
    obtain ⟨w,aw,wu,good,branch⟩ :=
      launchTrace qy ready far au (ur.trans rb) (show signAt j o y l u d hue from ⟨owner,arm,flag.1⟩)
    have wr := wu.trans ur
    rcases branch with done|⟨edge,spark⟩
    · exact ⟨y,w,aw,done,wr,good⟩
    refine ih y w right edge wr ?_ good spark
    obtain ⟨z,_,st,stp,old,_⟩ := spark
    have room : a+j.s.low ≤ w := (add_le_add (le_self_add.trans far)
      (limits j.s).2.2.2.1).trans edge.le
    obtain ⟨s,add⟩ := exists_add_of_le (le_add_self.trans room : j.s.low ≤ w)
    rw [add_comm] at add
    have nearA : a ≤ s := le_of_add_le_add_right (room.trans_eq add)
    have delay := paced ((strip x left).1.inside nearA le_rfl) (ready.trans nearA)
      (show y = Ten.shift x (!d) j.M.B from rfl) add.symm
      ((add_le_add_left Vr _).trans end₀) st stp old good.1.1.1 xt nt lat high.2.1 act eq wu lag
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at under
    exact lt_of_add_lt_add_right (delay.trans_lt under)

/-- A growth cell with its phase, calm or not. -/
def rawAt (j : Stage p e) (o x : ℤ) (l t : Time) (d hue : Bool) :=
  resident j.r j.h o ⟨x,t⟩ ∧ priorPhase j.s l t (age j.r j.h ⟨x,t⟩ 0) ∧
    (headAt j.r j.h ⟨x,t⟩).kind = .growth d ∧ (headAt j.r j.h ⟨x,t⟩).color = hue

private theorem rawTrace (q : Quiet j.s j.L j.h x a b) (ready : 2*j.s.high ≤ a)
    (far : a+2*j.s.high ≤ A) (start : A ≤ v) (end₀ : v ≤ b)
    (h : rawAt j o x l v d hue) :
    ∃ w, A ≤ w ∧ w ≤ v ∧ rawAt j o x l w d hue ∧
      (w ≤ A+j.s.high ∨ (A+j.s.high < w ∧ ignites j x w)) := by
  have held {u r : Time} (k : rawAt j o x l r d hue) (le : u ≤ r)
      (eq : j.h x u = j.h x r) : rawAt j o x l u d hue := by
    have hd := (j.data_eq eq 0).1
    refine ⟨?_,k.2.1.prev le (j.data_eq eq 0).2.2.1.symm,?_⟩
    · simpa only [resident,hd] using k.1
    rw [hd];exact k.2.2
  suffices step : ∀ t, A ≤ t → t ≤ v → switch j.h x t → rawAt j o x l t d hue →
      ∃ w, A ≤ w ∧ w ≤ v ∧ rawAt j o x l w d hue ∧
        (w ≤ A+j.s.high ∨ (A+j.s.high < w ∧ ignites j x w)) by
    obtain ⟨t,tv,sw,eq,last⟩ := Thirteen.latest j.ground.regular.right j.ground.regular.finite x v
    rcases le_total A t with ok|old
    · exact step t ok tv sw (held h tv eq.symm)
    have same : j.h x A = j.h x v := by
      by_contra bad
      obtain ⟨r,ar,rv,rs⟩ := change_between j.ground.regular.right start (Ne.symm bad)
      exact ar.not_ge ((last r rv rs).trans old)
    exact ⟨A,le_rfl,start,held h start same,.inl le_self_add⟩
  intro t at₀ tv sw sig
  obtain ⟨n,rfl⟩ := switches_integer j.gridline sw
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases le_or_gt (n:Time) (A+j.s.high) with cheap|late
    · exact ⟨_,at₀,tv,sig,.inl cheap⟩
    have gg := (j.quiet_test q ready (x:=x) (by simp)
      ((le_self_add.trans (far.trans (le_self_add.trans_lt late).le)).trans_lt
        (lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered))) (tv.trans end₀)).2
    have live := sig.1.1
    have away : (j.data x n).kind ≠ .member := sig.2.2.1.trans_ne (by simp)
    have on : j.present x n := (p.present j.n _).mpr live.1
    have dead : ¬ Control.firstRead (j.data x n) := fun r => live.2 r.1
    obtain ⟨t,st,nt,_⟩ := Thirteen.prior j.ground.regular.finite
      (zero_le.trans_lt late) sw
    have prev : j.present x t := by
      by_contra empty
      have birth : Ten.birth j.M.L j.h x n :=
        ⟨on,j.h x t,⟨t,nt.1, fun _ l h => throughout j.ground.regular.right nt l.le h⟩,empty⟩
      exact dead (initialized (late_valid (le_add_self.trans_lt late) gg birth) birth)
    have up : (n:Time) ≤ t+j.s.high := Fourteen.upper j.ground.tests nt prev
      (arm_self _ gg) j.ground.regular.right
    have ok : A ≤ t := le_of_add_le_add_right (late.le.trans up)
    obtain ⟨u,tu,lag,near,eq,act⟩ := Fourteen.observation j.ok.2
      j.ground.regular.right j.ground.regular.finite st nt prev gg
    have step : Control.Follows (j.inputAt x u) (j.data x n) := j.physical _ _ _ act
    change j.h x u = j.h x t at eq
    by_cases silent : (j.data x t).kind = .latent
    · exact ⟨_,at₀,tv,sig,.inr ⟨late,t,u,st,nt,silent,step,eq,lag,near.le⟩⟩
    have earlier : (j.inputAt x u).center.2.kind.live := by
      change (j.cell (j.h x u)).2.kind.live
      rw [eq];exact ⟨(p.present j.n _).mp prev,silent⟩
    have tag : badge d hue (headAt j.r j.h ⟨x,u⟩) :=
      WingLine.older step earlier ⟨sig.2.2.2,.inl sig.2.2.1⟩ away
    obtain ⟨kind,addr,nondec⟩ := arm_forward step earlier live away
    have changeAge :
        (headAt j.r j.h ⟨x,n⟩).age.val ≤ (headAt j.r j.h ⟨x,u⟩).age.val+1 := by
      obtain ⟨_,_,_,ageEq⟩ := arm_motion step earlier live away
      change (j.data x n).repair.age.val ≤ (Control.cells (j.inputAt x u)).center.age.val+1
      rw [←ageEq,Control.movement,Control.marchStep]
      dsimp only
      split
      · rename_i h
        rw [(plus_age h.2.2.1).1]
      exact Nat.le_succ _
    change (headAt j.r j.h ⟨x,u⟩).kind = (headAt j.r j.h ⟨x,n⟩).kind at kind
    change (headAt j.r j.h ⟨x,u⟩).addr = (headAt j.r j.h ⟨x,n⟩).addr at addr
    change (headAt j.r j.h ⟨x,u⟩).age.val ≤ (headAt j.r j.h ⟨x,n⟩).age.val at nondec
    have back : rawAt j o x l u d hue := by
      refine ⟨?_,sig.2.1.move lag ?_,kind.trans sig.2.2.1,tag.1⟩
      · simpa only [resident,kind,addr] using sig.1
      simp only [age,zero_mul,add_zero]; exact changeAge
    obtain ⟨m,rfl⟩ := switches_integer j.gridline st
    exact ih m (by exact_mod_cast nt.1) ok (nt.1.le.trans tv) st (held back tu.le eq.symm)

/-- A cell which was just written is not older than the end of the growth window. -/
private theorem rawGrant (f : Gap15.funded j.s) (sig : rawAt j o x l v d hue) (act : Control.Follows (j.inputAt x u) (j.data x v))
    (silent : (j.data x u).kind = .latent) : (headAt j.r j.h ⟨x,v⟩).age.val ≤ Gap15.stopAt j.s := by
  have now := sig.1
  have out : (j.data x v).kind ≠ .member := sig.2.2.1.trans_ne (by simp)
  obtain ⟨b,c,i,rule,_,_,eq,fit,child⟩ := act.nongerm silent now.1 now.2.1
  have zz : (j.data x v).kind = c := congrArg (fun y : Cell j.s => y.kind) child
  obtain ⟨g,_,pay⟩ := rule.2.2.resolve_left (fun h => out (zz.trans h.1))
  have sib := animation (Control.front (j.inputAt x u)).center.toCell _ b eq fit
  rw [← child] at sib
  have gap := pay.cap f
  rw [Bool.not_not] at gap
  change (j.data x v).repair.toCell.age.val ≤ _
  rw [sib.2.1]
  exact gap

/-- The fork for a cell which is not calm: where its line meets the early edge a calm cell of the arm is at hand. -/
theorem openFork (tie : Tie j) (f : Gap15.funded j.s)
    {c : ℤ} {N : ℕ} {r M : Time}
    (ready : 2*j.s.high ≤ a) (far : a+2*j.s.high ≤ A)
    (strip : ∀ x, |x-c| ≤ (N:ℤ)*j.s.B → Quiet j.s j.L j.h x a b ∧
      ∀ t, A ≤ t → t ≤ r → j.priorCell o l ⟨x,t⟩ →
        (headAt j.r j.h ⟨x,t⟩).kind ≠ .member)
    (start : A ≤ r) (end₀ : r+j.s.low ≤ b)
    (time : F ≤ A+(N:Time)*(1000000*j.s.low))
    (sig : rawAt j o c l r d hue)
    (ease : ∀ x t, A ≤ t → t ≤ A+j.s.high → t ≤ r → rawAt j o x l t d hue → ¬calm (headAt j.r j.h ⟨x,t⟩) →
      ∃ y w, t ≤ w+M ∧ w ≤ t ∧ j.priorCell o l ⟨y,w⟩ ∧ badge d hue (headAt j.r j.h ⟨y,w⟩)) :
    (∃ x w, A ≤ w+M ∧ w ≤ A+j.s.high ∧ w ≤ r ∧ j.priorCell o l ⟨x,w⟩ ∧ badge d hue (headAt j.r j.h ⟨x,w⟩)) ∨
      ∃ w, F ≤ w ∧ w ≤ r ∧ signAt j o c l w d hue ∧
        (headAt j.r j.h ⟨c,w⟩).age.val ≤ Gap15.stopAt j.s := by
  have center : |c-c| ≤ (N:ℤ)*j.s.B := by simp;positivity
  obtain ⟨v,lo,hi,h,alt⟩ := rawTrace (strip c center).1 ready far start (le_self_add.trans end₀) sig
  by_cases still : calm (headAt j.r j.h ⟨c,v⟩)
  · rcases pacedFork tie f ready far (fun x near => ⟨(strip x near).1,fun t at₀ tv => (strip x near).2 t at₀ (tv.trans hi)⟩)
      lo ((add_le_add_left hi _).trans end₀) time ⟨⟨h.1,still,h.2.1⟩,h.2.2⟩ with ⟨x,w,at₀,edge,wv,s⟩|⟨w,after,wv,s,young⟩
    · exact .inl ⟨x,w,at₀.trans le_self_add,edge,wv.trans hi,s.1,s.2.2,.inl s.2.1⟩
    · exact .inr ⟨w,after,wv.trans hi,s,young⟩
  rcases alt with edge|⟨_,t,u,_,_,lat,act,eq,_,_⟩
  · obtain ⟨y,w,vw,wv,cell,tag⟩ := ease c v lo edge hi h still
    exact .inl ⟨y,w,lo.trans vw,wv.trans edge,wv.trans hi,cell,tag⟩
  · have silent : (j.data c u).kind = .latent := by unfold data;rw [eq];exact lat
    have young := rawGrant f h act silent
    refine (still (.inl ?_)).elim
    have cut := (Gap15.funded.fit f).2.2
    have q := (stages j.s).1
    change (headAt j.r j.h ⟨c,v⟩).age.val < j.s.U-2
    simp only [Gap15.shrinkAges] at cut
    omega

end
end Gacs.Paper.Frontier.Stage.WingLine
