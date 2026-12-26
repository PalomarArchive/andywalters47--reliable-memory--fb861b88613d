module

public import Wait.FlagWord
public import Vote.Path
public import Gacs.Paper.Frontier.CurtainStand
public import Gacs.Paper.Frontier.CrossingTrace
public import Gacs.Paper.Frontier.RowVote

/-! CLAUDE_1, 23 December 2026. §§19.3–6, 20.2. A strike on the middle pass reaches at most one of the three
stored copies of a side flag. The other two are the same in passes 0 and 2. So the vote can only change
if the three copies already disagreed at pass 0. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open scoped Template.Eval
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 4300
set_option maxHeartbeats 2300000
open Loading.Adj Live.Parity.Height
open Live.Parity Deposit.Charge.Any Legal
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow}
    {r k : Fin 3} {i : ℕ} {u v : Time} {s : Six.Schedule e}

/-- One mask for the window: only columns near one place can be touched. -/
theorem safe_columns (e : j.RecoveryWindow) : ∃ z : ℕ, ∀ i, Stage.inside j.s i Curtain.radius →
    (i + Curtain.radius < z ∨ z + 59 + Curtain.radius < i) → j.cleanStrip e.y i Curtain.radius e.u e.v := by
  obtain ⟨z,all⟩ := Curtain.cover e
  refine ⟨z,fun i mid far n near w date => ?_⟩
  by_contra bad
  have b := all n ⟨(around.inner mid near).2.trans' (Nat.lt_succ_self n),w,date,bad⟩
  have x : around i Curtain.radius n := near
  unfold Stage.around at x
  omega

theorem column_holds (s : Six.Schedule e) (mid : Stage.inside j.s i Curtain.radius)
    (safe : j.cleanStrip e.y i Curtain.radius e.u e.v) : Holds s i := by
  intro a b ua ab bt dry
  have room : 400000000 ≤ j.s.plan.R := funded j
  have at' := (le_self_add.trans ab).trans bt.le
  have band := fun v d => Curtain.stand s.above room mid safe ua ab dry (v:=v) d
  obtain ⟨life,free⟩ := Stage.patch_ready (mid.smaller (by decide))
    (safe.sub (by decide) ua s.above.date.2) at' (fun v d => (band v d).1)
  exact ⟨life,fun v d => (band v ⟨d.1,d.2.le⟩).2 d.2,free⟩

/-- From its reset in an undamaged pass, a column away from the strike is one member run up to the summit. -/
theorem road {p : Record e r} (hp : fitsSix e s r p) (on : i < j.s.Q) (paid : Holds s i) :
    Path s i (p.run.boot i) := by
  have la := p.run.launch i on
  have start : s.ca r ≤ p.run.boot i := by rw [← hp.2.1]; exact le_self_add.trans la.warm.le
  have stop : (p.run.boot i : Time) ≤ s.cb r := by rw [← hp.2.2.1]; exact la.ends
  have cut := s.compute r
  have bound := stop.trans_lt cut.right.hi
  have z := roundZone s hp.2.2.2
  have a := paid _ _ cut.left.lo.le (length s r) cut.right.hi hp.2.2.2
  have hot := (congrArg (EarlyStrip.margin j) hp.2.1).symm.trans_lt
    (p.run.passage.heated on (le_self_add.trans la.warm.le) la.ends ((Nat.le_succ _).trans la.post.ge))
  have warm : j.pinTime (s.ca r) Twelve.reach ≤ p.run.boot i := by
    rw [j.pin_cost]
    exact (add_le_add_right (mul_le_mul_of_nonneg_right
      (by norm_num : (2814:Time) ≤ 2820) zero_le) _).trans hot.le
  refine ⟨bound,a.1.during start bound.le le_rfl,on,?_,?_,?_⟩
  · exact fun _ d => Curtain.atPitch (Gap15.affordable (funded j)) a
      (z.strip.rows _ ⟨le_rfl,cut.order.le⟩) on ⟨start.trans d.1,d.2.le⟩
  · exact fun _ d => a.2.1 _ ⟨start.trans d.1,d.2⟩
  · exact fun _ _ l => Curtain.clock a (warm.trans l)

/-- One paid step of a member past Compute keeps its stored neighbour record. -/
theorem latch_step {x y : j.L.S} (paid : Ten.allowed j.M.L j.M.Tr x y)
    (member : (j.cell x).2.kind = .member) (still : (j.cell y).2.kind = .member)
    (early : (j.cell x).2.core.val.age.val < j.s.U-1)
    (late : j.s.compute ≤ (j.cell x).2.core.val.age.val) :
    (Caller.bank (Ribbon.receiver305 g).frame j.n y).latch =
      (Caller.bank (Ribbon.receiver305 g).frame j.n x).latch := by
  let a := Ribbon.receiver305 g
  obtain ⟨input,rfl,step⟩ := paid
  have alive : (a.frame.cell j.n y).2.kind.live := by
    change (j.cell y).2.kind.live
    rw [still];decide
  have live : (a.frame.cell j.n input.center).2.kind = .member := member
  obtain ⟨aux,adv,panel,panel₁,mem⟩ := Loading.memoryStep (n:=j.n) a step alive early.ne
  obtain ⟨_,_,⟨head,old⟩,_⟩ := Caller.Field.fullStep (n:=j.n) a step alive early.ne
  let I := Caller.Field.portsAt a.frame j.n input
  have day : I.center.head = Live.face (j.cell input.center).2 I.center.old.fresh := by
    exact head.trans (by rw [show I.center.old = Caller.bank a.frame j.n input.center from old];rfl)
  let a₀ := issueWith Live.Recover.Receiver.program j.s ⟨.guarded,305,aux⟩ I false adv panel
  have h : j.s.compute ≤ I.center.head.age := by rw [day]; exact late
  have stay : a₀.mail.latch = I.center.old.latch := by
    have member : I.center.head.member = true := by rw [day];exact decide_eq_true live
    have far : 4*j.s.Q < I.center.head.age := by
      have size := (stages j.s).1
      have p : 0 < j.s.next.P := (Eleven.lengths j.s.plan (j.s.n+1)).2.2.1
      have bound : 4 < j.s.plan.R := lt_of_lt_of_le (by decide) j.s.plan.large
      refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ?_ (by omega)) h
      exact lt_of_lt_of_le bound (le_trans (Nat.le_mul_of_pos_left _ j.s.plan.positive)
        (Nat.le_mul_of_pos_right _ p))
    have raw : a₀ = _ := Deck23.issue_late _ _ _ _ _ _ _ h
    rw [raw]
    simp only [rawIssue,Bool.false_eq_true,member,↓reduceIte,armedHear,
      decide_eq_false far.not_ge,Bool.false_and,Bool.and_false,hear,h,decide_true,Bool.or_true]
  have eq : a₀.mail.latch = (Caller.bank a.frame j.n input.center).latch :=
    stay.trans (congrArg Memory.latch old)
  have size : (Store.latch j.s).ok a₀.mail.latch := by rw [eq]; exact Loading.legalLatch _ live
  have exactMem : Caller.bank a.frame j.n y = Store.load j.s panel₁ (Store.store j.s a₀.mail) := mem
  rw [exactMem,Store.heard_back _ _ _ size,eq]

/-- One paid step of a member between the idle quarter and Process keeps its voted flag. -/
theorem row_step {x y : j.L.S} {n : ℕ} (paid : Ten.allowed j.M.L j.M.Tr x y)
    (member : (j.cell x).2.kind = .member) (still : (j.cell y).2.kind = .member)
    (early : (j.cell x).2.core.val.age.val < j.s.U-1)
    (addr : (j.cell x).2.core.val.addr.val = i) (on : i < j.s.Q) (mark : OnRow n)
    (late : enter j.s ≤ (j.cell x).2.core.val.age.val)
    (cap : (j.cell x).2.core.val.age.val + 1 < j.s.process) :
    (Caller.bank (Ribbon.receiver305 g).frame j.n y).narrow n =
      (Caller.bank (Ribbon.receiver305 g).frame j.n x).narrow n := by
  obtain ⟨z,adv,mem,_,site,age,old,rows⟩ :=
    (Banks.Patch.update (Ribbon.receiver305 g) j paid member still early addr on (funded j)).rows
  have own : Pulse.own n := by unfold OnRow at mark;unfold Pulse.own;omega
  have tap : n < Live.Ribbon.count := by
    unfold OnRow at mark;exact mark.2.trans (by decide)
  have step := assigned (s:=j.s) z adv (Access.utility j.s.next) mem
    (by rw [age];exact le_self_add.trans late) (by rw [age];exact cap) own (cmd:=.keep)
    (by rw [site,age];exact rowAfter mark on (Ribbon.receiver305 g).scale late)
  refine (rows n tap).trans (step.trans ?_)
  rw [old];rfl

/-- A column away from the strike shows the same flags in two undamaged passes, whatever hit between. -/
theorem kept_tag {p : Record e r} {q : Record e k} (hp : fitsSix e s r p) (hq : fitsSix e s k q)
    (lt : r < k) (on : i < j.s.Q) (paid : Holds s i) (d : Bool) :
    q.vote.tagAt d i = p.vote.tagAt d i := by
  have way := road hp on paid
  have lp := p.run.launch i on
  have lq := q.run.launch i on
  have after := calm_after hp hq lt
  have le : (p.run.boot i : Time) ≤ q.run.boot i :=
    lp.ends.trans (after.trans (le_self_add.trans lq.warm.le))
  have last : (q.run.boot i : Time) < s.summit := by
    have := (s.compute k).right.hi
    rw [← hq.2.2.1] at this
    exact lq.ends.trans_lt this
  have cap := (interval j.s k (funded j)).2.2.1
  have size := (stages j.s).1
  have top : heightAt j e.y i (q.run.boot i) + 1 < j.s.process := by
    rw [lq.post];omega
  have ready : enter j.s ≤ heightAt j e.y i (p.run.boot i) := by
    refine le_trans ?_ ((Nat.le_succ _).trans lp.post.ge)
    unfold enter resetAge Wave.origin
    omega
  have mark : OnRow (rowRail d) := by
    have := Bool.toNat_le d
    unfold Legal.OnRow Adj.rowRail Slot.flag;omega
  have keep := Crossing.localTrace (a:=Ribbon.receiver305 g) (j:=j) (o:=e.y) (i:=i)
    (fun a m => enter j.s ≤ a ∧
      m.narrow (rowRail d) =
        (Crossing.memory (Ribbon.receiver305 g) j e.y i (p.run.boot i)).narrow (rowRail d))
    (way.life.during le_rfl le last.le) (fun _ t => way.low _ ⟨t.1,t.2.trans_lt last⟩) ⟨ready,rfl⟩ (by
      intro v w hv hw order auth _ ih
      have dv := hv.2.trans last
      have up := way.mono v _ hv.1 hv.2.le last.le
      refine ⟨ih.1.trans (way.mono v w hv.1 order.le (hw.2.trans last.le)),?_⟩
      exact (row_step auth (way.life.live v ⟨hv.1,dv.le⟩) (way.life.live w ⟨hw.1,hw.2.trans last.le⟩)
        (way.low v ⟨hv.1,dv⟩) (way.addr v ⟨hv.1,dv⟩) on mark ih.1
        ((Nat.add_le_add_right up 1).trans_lt top)).trans ih.2)
  exact keep.2

/-- Two of the three copies are out of reach of any one strike. -/
theorem two_kept (s : Six.Schedule e) (x : Record e 0) (y : Record e 2)
    (hx : fitsSix e s 0 x) (hy : fitsSix e s 2 y) (d : Bool) :
      (y.vote.tagAt d (RelayVote.left j.s.Q) = x.vote.tagAt d (RelayVote.left j.s.Q) ∧
        y.vote.tagAt d (RelayVote.mid j.s.Q) = x.vote.tagAt d (RelayVote.mid j.s.Q)) ∨
      (y.vote.tagAt d (RelayVote.left j.s.Q) = x.vote.tagAt d (RelayVote.left j.s.Q) ∧
        y.vote.tagAt d (RelayVote.right j.s.Q) = x.vote.tagAt d (RelayVote.right j.s.Q)) ∨
      (y.vote.tagAt d (RelayVote.mid j.s.Q) = x.vote.tagAt d (RelayVote.mid j.s.Q) ∧
        y.vote.tagAt d (RelayVote.right j.s.Q) = x.vote.tagAt d (RelayVote.right j.s.Q)) := by
  obtain ⟨z,safe⟩ := safe_columns e
  obtain ⟨l,m,h⟩ := Adj.locations (s:=j.s)
  have big := s.above.core.size
  have rad : Curtain.radius = 1000000063 := rfl
  have keep : ∀ i, Stage.inside j.s i Curtain.radius →
      (i + Curtain.radius < z ∨ z + 59 + Curtain.radius < i) → i < j.s.Q →
      y.vote.tagAt d i = x.vote.tagAt d i := fun i a b on =>
    kept_tag hx hy (by decide) on (column_holds s a (safe i a b)) d
  have il : Stage.inside j.s (RelayVote.left j.s.Q) Curtain.radius := by
    unfold Stage.inside RelayVote.left; omega
  have im : Stage.inside j.s (RelayVote.mid j.s.Q) Curtain.radius := by
    unfold Stage.inside RelayVote.mid; omega
  have ir : Stage.inside j.s (RelayVote.right j.s.Q) Curtain.radius := by
    unfold Stage.inside RelayVote.right; omega
  have pick : ((RelayVote.left j.s.Q + Curtain.radius < z ∨ z+59+Curtain.radius < RelayVote.left j.s.Q) ∧
        (RelayVote.mid j.s.Q + Curtain.radius < z ∨ z+59+Curtain.radius < RelayVote.mid j.s.Q)) ∨
      ((RelayVote.left j.s.Q + Curtain.radius < z ∨ z+59+Curtain.radius < RelayVote.left j.s.Q) ∧
        (RelayVote.right j.s.Q + Curtain.radius < z ∨ z+59+Curtain.radius < RelayVote.right j.s.Q)) ∨
      ((RelayVote.mid j.s.Q + Curtain.radius < z ∨ z+59+Curtain.radius < RelayVote.mid j.s.Q) ∧
        (RelayVote.right j.s.Q + Curtain.radius < z ∨ z+59+Curtain.radius < RelayVote.right j.s.Q)) := by
    unfold RelayVote.left RelayVote.mid RelayVote.right
    omega
  rcases pick with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · exact .inl ⟨keep _ il a l,keep _ im b m⟩
  · exact .inr (.inl ⟨keep _ il a l,keep _ ir b h⟩)
  exact .inr (.inr ⟨keep _ im a m,keep _ ir b h⟩)

/-- The three stored copies of each flag agree when the first pass reads them. -/
def EqualTags (e : j.RecoveryWindow) (s : Six.Schedule e) : Prop :=
  ∀ x : Record e 0, fitsSix e s 0 x → ∀ d, ∃ b,
    x.vote.tagAt d (RelayVote.left j.s.Q) = b ∧ x.vote.tagAt d (RelayVote.mid j.s.Q) = b ∧
    x.vote.tagAt d (RelayVote.right j.s.Q) = b

/-- **Equal copies at the first pass settle the side flags.** -/
theorem EqualTags.stay (h : EqualTags e s) : TagsStay e s :=
  stay_of_equal h (two_kept s)

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any.EqualTags.stay
