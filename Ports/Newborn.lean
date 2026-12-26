module

public import Wait.WindowSplit
public import Gacs.Paper.Frontier.DuetNewPass
public import Gacs.Paper.Frontier.DuetCutoffCoverage
public import Gacs.Paper.Frontier.DuetRegrants
public import Gacs.Paper.Frontier.DuetChainConnected
public import Gacs.Paper.Frontier.DuetDateStock
public import Gacs.Paper.Frontier.DuetSettleWindow
public import Gacs.Paper.Frontier.DuetFromSettled

/-! CLAUDE_1, 24 December 2026. The lab's `FreshSource` and `ReturnRow` proofs (Return21, Spent21)
up to the first snapshot of a new row, without the clause that no full mature row stands at the start
of the stretch. That clause is used only for the colour of the first print. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c l : Time} {dye : Bool}


open Spine.Passage.Chain
variable {d : Time}


/-- A clean stretch, with no condition on what stands at its start. -/
structure OpenWindow (j : MachineStage g) (o : ℤ) (w v : Time) : Prop where
  ready : 1200*j.s.high ≤ w
  clear : ∀ q, q ≤ v → w ≤ q+2*j.s.high →
    ∀ i < j.s.Q, deepPast j.s j.L j.h (Nineteen.place j.s o i) q

structure OpenSource (j : MachineStage g) (o : ℤ) (w : Time) (X : ℤ) (b v : Time) : Prop extends OpenWindow j o w v where
  paid : w+1200*(j.s.Q:Time)*j.s.high ≤ b
  owner : LastOwner (g:=g) j o X b v

structure OpenRow (j : MachineStage g) (o : ℤ) (p b t a w : Time) (dye : Bool) : Prop where
  window : OpenWindow j o p t
  start : p ≤ a
  floor : 2*j.s.high ≤ a
  ready : a+267*j.s.high < w
  date : w+1033*(j.s.Q:Time)*j.s.high = b
  quote : b = a+1200*(j.s.Q:Time)*j.s.high
  voted : Splice.Voted j o a w dye
  done : b ≤ t

theorem OpenWindow.survey (win : OpenWindow j o p h) (done : t ≤ h)
    (after : p ≤ t+2*j.s.high) (floor : 2*j.s.high ≤ a) (span : t ≤ a+reachSpan j.s) :
    Splice.Survey j o a t :=
  fun i on => ⟨win.clear t done after i on,floor,span⟩

theorem OpenWindow.view (win : OpenWindow j o p h) (done : t ≤ h)
    (after : p ≤ t+2*j.s.high) (floor : 2*j.s.high ≤ t) (on : i < j.s.Q) :
    viewed j.A (pitch j o i) t := by
  have search := win.survey done after floor le_self_add
  exact (search.site (l:=(i:ℤ)) (by unfold innerAddr;omega)).2 t ⟨le_rfl,le_rfl⟩

theorem OpenSource.noRelapse (src : OpenSource j o p x b t) {y : ℤ}
    (terminal : belonging j.A o y t) (z : ℤ) (v : Time)
    (early : b+1200*(j.s.Q:Time)*j.s.high ≤ v) (done : v ≤ t)
    (base : Twelve.colony z (atCell j.A ⟨z,v⟩).toHead = o)
    (old : Mature (atCell j.A ⟨z,v⟩) (15000000*j.s.Q)) : False := by
  have last := src.owner
  have pv : p ≤ v := (le_self_add.trans src.paid).trans (le_self_add.trans early)
  let M := (j.s.Q:Time)*j.s.high
  have high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have qsize := (stages j.s).1
  have wide : 3*j.s.high ≤ M :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show 3 ≤ j.s.Q by omega)) zero_le
  rw [mul_assoc] at early
  change b+1200*M ≤ v at early
  obtain ⟨a,aa⟩ := exists_add_of_le (show 1190*M ≤ v by
    rify at early high wide ⊢;linarith only [early,high,wide,NNReal.coe_nonneg b])
  let w := a+2*j.s.high
  let u := w+600*M
  have floor : 2*j.s.high ≤ a := by
    rify at early high wide aa ⊢;linarith only [early,high,wide,aa,NNReal.coe_nonneg b]
  have span : v ≤ a+reachSpan j.s := by
    unfold reachSpan
    rw [mul_assoc]
    change v ≤ a+10000000*M
    rify at aa high wide ⊢;linarith only [aa,high,wide]
  have bw : b < w := by
    unfold w
    rify at aa early wide high ⊢;linarith only [aa,early,wide,high]
  have sw : a+j.s.high < w := by
    unfold w
    rify at high ⊢;linarith only [high]
  have pay : u+oldLag j.s j.s.Q ≤ v := by
    have eq : oldLag j.s j.s.Q = 533*M := by unfold oldLag M;ring
    rw [eq]
    unfold u w
    rify at wide high aa ⊢;linarith only [wide,high,aa]
  have endAt : w ≤ t := le_self_add.trans ((le_self_add.trans pay).trans done)
  have scan : Survey j o a v := fun i site => ⟨src.clear _ done (pv.trans le_self_add) i site,floor,span⟩
  have sheet := oldSurvey j (Ridge.Sprout.funds j) scan base old le_rfl (sw.trans_le le_self_add) pay
  have gap (X : ℤ) (q : Time) (lo : w ≤ q) (hi : q ≤ w+600*(j.s.Q:Time)*j.s.high)
      (active : belonging j.A o X q) : False := by
    obtain ⟨i,on,rfl⟩ := Cradle.Splice.spot active
    rw [mul_assoc] at hi
    exact ((sheet i on).1 _ (sw.trans_le lo) hi).1.former active.2
  obtain ⟨Y,n,st,finish,act⟩ := firstFrom terminal endAt (.inr gap)
  exact (bw.trans_le st).not_ge (last.2.2 Y n finish act)

theorem OpenSource.datedSource (src : OpenSource j o p x b t) :
    ∃ a w d, OpenRow j o p b t a w d ∧
      ∃ u, u+500*(j.s.Q:Time)*j.s.high = b ∧ u < b ∧
        Twelve.colony x (atCell j.A ⟨x,u⟩).toHead = o ∧
        Mature (atCell j.A ⟨x,u⟩) (768*j.s.Q) ∧ beforeFinish (atCell j.A ⟨x,u⟩) ∧
        (atCell j.A ⟨x,u⟩).color = d := by
  have bt := src.owner.2.1
  have first := src.owner.1
  have lag := src.paid
  let M := (j.s.Q:Time)*j.s.high
  have high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have qsize := (stages j.s).1
  have wide : 3*j.s.high ≤ M :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show 3 ≤ j.s.Q by omega)) zero_le
  rw [mul_assoc] at lag
  change p+1200*M ≤ b at lag
  have pos : 0 < M := lt_of_lt_of_le (by positivity) wide
  obtain ⟨a,aa⟩ := exists_add_of_le (by
    rify at lag pos ⊢;linarith only [pos,lag,NNReal.coe_nonneg p] : 1200*M ≤ b)
  obtain ⟨u,uu⟩ := exists_add_of_le (by
    rify at lag pos ⊢;linarith only [pos,lag,NNReal.coe_nonneg p] : 500*M ≤ b)
  have pa : p ≤ a := by rw [aa,add_comm] at lag;exact le_of_add_le_add_left lag
  have floor : 2*j.s.high ≤ a :=
    (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 1200) zero_le).trans
      (src.ready.trans pa)
  have pu : p ≤ u := pa.trans (by rify at aa uu pos ⊢;linarith only [aa,uu,pos])
  have span : b ≤ a+reachSpan j.s := by
    unfold reachSpan
    rw [mul_assoc]
    change b ≤ a+10000000*M
    rify at aa pos ⊢;linarith only [aa,pos]
  have prev : u < b := by rify at uu pos ⊢;linarith only [uu,pos]
  have price : b+j.s.high ≤ u+512*j.s.Q*j.s.high := by
    rw [mul_assoc]
    change b+j.s.high ≤ u+512*M
    rify at uu pos wide high ⊢;linarith only [uu,pos,wide,high]

  let v := a+600*M
  let w := a+167*M
  have cost : b = v+600*(j.s.Q:Time)*j.s.high := by
    rw [mul_assoc];change b = v+600*M
    rw [aa];unfold v;ring
  have paid : v+j.s.high < u := by
    unfold v
    rify at wide aa uu high pos ⊢;linarith only [wide,aa,uu,high,pos]
  have history₀ : Survey j o v b :=
    fun i on => ⟨src.clear b bt ((le_self_add.trans src.paid).trans le_self_add) i on,floor.trans le_self_add,span.trans (add_le_add_left le_self_add _)⟩
  obtain ⟨base,old,role⟩ := sourceOfGap (Ridge.Sprout.funds j) history₀ first cost paid prev price
  have back : a+267*j.s.high < w := by
    unfold w
    rify at wide high ⊢;linarith only [wide,high]
  have near : w+oldLag j.s j.s.Q = u := by
    have eq : oldLag j.s j.s.Q = 533*M := by unfold oldLag M;ring
    rw [eq]
    unfold w
    rify at aa uu ⊢;linarith only [aa,uu]
  have paidRow : Survey j o a u :=
    fun i on => ⟨src.clear u (prev.le.trans bt) (pu.trans le_self_add) i on,floor,prev.le.trans span⟩
  refine ⟨a,w,_,⟨src.toOpenWindow,pa,floor,back,?_,?_,Cradle.Splice.dated j (Ridge.Sprout.funds j)
    paidRow base old back near,bt⟩,u,?_,prev,base,old,role,rfl⟩
  · rw [mul_assoc];change w+1033*M = b
    rw [aa];unfold w;ring
  · rw [mul_assoc];exact aa.trans (add_comm _ _)
  rw [mul_assoc];exact (add_comm _ _).trans uu.symm



namespace OpenRow
variable (row : OpenRow j o p b h a u dye)
include row

theorem past : a+j.s.high < u :=
  (add_le_add_right (le_mul_of_one_le_left zero_le
    (by norm_num : (1:Time) ≤ 267)) _).trans_lt row.ready

end OpenRow

namespace OpenSource
variable (src : OpenSource j o p x b t) (row : cohort j.r j.h o t)
include src row

theorem swept (floor : 4*j.s.high < b)
    (date : b+oldLag j.s j.s.Q ≤ v) (done : v ≤ t)
    (base : Twelve.colony X (atCell j.A ⟨X,v⟩).toHead = o) :
    ¬Mature (atCell j.A ⟨X,v⟩) (15000000*j.s.Q) := by
  have owner := src.owner
  have pv : p ≤ v := (le_self_add.trans src.paid).trans (le_self_add.trans date)
  rcases le_total (b+1200*(j.s.Q:Time)*j.s.high) v with late|early
  · exact src.noRelapse (Sprout.stamped row (show 0 < j.s.Q by have := (stages j.s).1;omega))
      X v late done base
  intro old
  have fee : 2*j.s.high ≤ b :=
    (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 4) zero_le).trans floor.le
  obtain ⟨a,eq⟩ := exists_add_of_le fee
  have pos := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have warm : 2*j.s.high ≤ a := by rify at floor eq ⊢;linarith only [floor,eq]
  have paid : a+j.s.high < b := by rify at eq pos ⊢;linarith only [eq,pos]
  have span : v ≤ a+reachSpan j.s := by
    have bound : j.s.high ≤ (j.s.Q:Time)*j.s.high := le_mul_of_one_le_left zero_le
      (by exact_mod_cast (show 1 ≤ j.s.Q by have := (stages j.s).1;omega))
    unfold reachSpan
    rw [mul_assoc] at early ⊢
    rify at bound early eq pos ⊢
    linarith only [bound,early,eq,pos]
  have survey : Survey j o a v := fun k on => ⟨src.clear v done (pv.trans le_self_add) k on,warm,span⟩
  have sheet := oldSurvey j (Sprout.funds j) survey base old le_rfl paid date
  obtain ⟨k,ok,loc⟩ := Cradle.Splice.spot owner.1.1
  subst x
  exact (((sheet k ok).1 b paid le_rfl).1.former owner.1.1.2)

theorem lastStock (floor : 4*j.s.high < b) :
    ∃ q n, LastStock (g:=g) j o b t q n := by
  let P (k : ℕ) := b ≤ (k:Time) ∧ ∃ y, Twelve.colony y (atCell j.A ⟨y,(k:Time)⟩).toHead = o ∧
    Mature (atCell j.A ⟨y,(k:Time)⟩) (15000000*j.s.Q)
  have last (q : Time) (first : b ≤ q)
      (max : ∀ k : ℕ, (k:Time) ≤ t → P k → (k:Time) ≤ q) : Spent (g:=g) j o (q+1) t := by
    intro v range y base old
    have eq : atCell j.A ⟨y,v⟩ = atCell j.A ⟨y,(⌊v⌋₊:Time)⟩ :=
      congrArg (fun c => (j.cell c).2.core.val) (j.gridline y v)
    have later := lt_of_add_lt_add_right (range.1.trans_lt (Nat.lt_floor_add_one v))
    rw [eq] at base old
    exact later.not_ge (max _ ((Nat.floor_le zero_le).trans range.2)
      ⟨first.trans later.le,y,base,old⟩)
  by_cases some : ∃ k : ℕ, (k:Time) ≤ t ∧ P k
  · obtain ⟨k,kt,p⟩ := some
    let h := Nat.findGreatest P ⌊t⌋₊
    have found : P h := Nat.findGreatest_spec (P:=P) (Nat.le_floor kt) p
    obtain ⟨start,y,home,old⟩ := found
    obtain ⟨n,site,eq⟩ := Cradle.Splice.writer home
    have ht : (h:Time) ≤ t :=
      (Nat.cast_le.mpr (Nat.findGreatest_le (P:=P) _)).trans (Nat.floor_le zero_le)
    refine ⟨h,n,site,start,?_,Or.inr ?_,last _ start ?_⟩
    · exact le_of_not_ge (fun late => src.swept row floor late ht home old)
    · change y = pitch j o n at eq
      rw [←eq]
      exact ⟨home,old⟩
    exact fun _ le hit => Nat.cast_le.mpr (Nat.le_findGreatest (Nat.le_floor le) hit)
  exact ⟨b,0,by have := (stages j.s).1; omega,le_rfl,le_self_add,Or.inl rfl,
    last _ le_rfl (fun k early hit => (some ⟨k,early,hit⟩).elim)⟩

end OpenSource


namespace OpenRow
variable (seed : OpenRow j o p b t a w dye)
include seed

theorem web (start : w ≤ u) (done : v ≤ t)
    (after : 4*j.s.high ≤ u) (short : v ≤ u+4000000000*j.s.high) :
    j.watchedRow o u v := by
  have room : p+3*j.s.high ≤ u :=
    (add_le_add seed.start (mul_le_mul_of_nonneg_right
      (by norm_num : (3:Time) ≤ 267) zero_le)).trans (seed.ready.le.trans start)
  obtain ⟨h,eu⟩ := exists_add_of_le after
  let l := h+2*j.s.high
  have sum : l+2*j.s.high = u := by unfold l;rw [eu];ring
  have old : 2*j.s.high ≤ l := le_add_self
  have span : v ≤ l+reachSpan j.s := by
    apply short.trans
    rw [←sum,add_assoc,←add_mul]
    unfold reachSpan
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show 2+4000000000 ≤ 10000000*j.s.Q by have := reach_modulus j.s;omega))
      zero_le) _
  intro i left
  refine ⟨(mul_le_mul_of_nonneg_right (by norm_num : (3:Time) ≤ 4) zero_le).trans after,?_⟩
  intro y near z order last
  have small : |y-pitch j o i| ≤ (j.s.B:ℤ) := by
    rcases near with rfl|⟨r,rfl⟩
    · change |pitch j o i - pitch j o i| ≤ _;simp
    change |Ten.shift (pitch j o i) r j.s.B - pitch j o i| ≤ _
    cases r <;> simp [Ten.shift]
  have date : l < z+j.s.high := by
    change u < z+3*j.s.high at order
    rw [←sum,show z+3*j.s.high = z+j.s.high+2*j.s.high by ring] at order
    exact lt_of_add_lt_add_right order
  have late : p ≤ v := (lt_of_add_lt_add_right (room.trans_lt order)).le.trans last
  exact strip_test (r:=j.r) (c:=j.c) (M:=j.M) rfl rfl rfl
    (seed.window.clear _ done (late.trans le_self_add) i left) old span (y:=pitch j o i) (by simp) small date last

theorem coverage (start : w ≤ u) (stop : v ≤ t) :
    Coverage (g:=g) j o u v := by
  constructor
  · intro A B early endAt floor span
    refine ⟨floor,span,?_⟩
    intro i site x near
    rcases le_or_gt A B with order|rev
    · have past : p ≤ B :=
        seed.start.trans (le_self_add.trans (seed.ready.le.trans (start.trans (early.trans order))))
      have area : Search j.s j.L j.h (pitch j o i) A B :=
        ⟨seed.window.clear B (endAt.trans stop) (past.trans le_self_add) i site,floor,span⟩
      exact ⟨strip_scan (r:=j.r) (c:=j.c) (M:=j.M) rfl rfl rfl rfl
        j.ground area.dry floor span _ near,fun y r => j.see area near r.1 r.2⟩
    have enough : j.s.high ≤ A :=
      (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 2)).trans floor
    exact ⟨⟨j.ground,rfl,rfl,rfl,enough,
      fun _ h _ => (rev.not_ge (h.1.le.trans h.2)).elim,
      fun _ _ h => (rev.not_ge (h.1.trans h.2)).elim⟩,
      fun _ h => (rev.not_ge (h.1.trans h.2)).elim⟩
  exact fun first last floor short => seed.web (start.trans first) (last.trans stop) floor short

theorem young (start : w ≤ v) (last : v ≤ t)
    (soon : v < w+(j.s.compute:Time)*j.s.low) (on : i < j.s.Q)
    (mem : belonging j.A o (pitch j o i) v) :
    posAge j (pitch j o i) v < j.s.compute := by
  let A := Ribbon.receiver305 g
  have ahead := seed.floor.trans (le_self_add.trans seed.past.le)
  have pw := seed.start.trans (le_self_add.trans seed.past.le)
  have watch : Watch (a:=A) j o i w v := by
    refine ⟨ahead,soon,?_,?_⟩
    · intro l site z early cone
      exact seed.window.view (cone.date.trans last) ((pw.trans early.le).trans le_self_add)
        (ahead.trans early.le) site
    intro l site
    have stock := ((seed.voted l site).1.1 w seed.past le_rfl).1
    exact ⟨stock.live,stock.former⟩
  have paid := regrants A j watch i on v start (by simp [arrives]) mem
  by_contra! violation
  exact (paid.trans_lt soon).not_ge
    (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr violation) zero_le) _)

end OpenRow


namespace OpenRow
variable (seed : OpenRow j o p b t a w dye)
include seed

theorem emptyWing (stock : LastStock (g:=g) j o b t q n)
    (gap : AfterGap (g:=g) j o x b) (endAt : q ≤ t)
    (stamp : u+100000*j.s.high = q)
    (near : |y-pitch j o n| ≤ 107*(j.s.B:ℤ))
    (range : z ∈ Set.Icc u (u+4*j.s.high)) : ¬belonging j.A o y z := by
  have date := seed.date
  have floor := seed.floor.trans (le_self_add.trans seed.past.le)
  have pq : p ≤ q := seed.start.trans (le_self_add.trans
    (seed.past.le.trans (le_self_add.trans (seed.date.le.trans stock.after))))
  intro hit
  obtain ⟨openAt,span,_,wide⟩ := stockDates stock date
  have pos := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  obtain ⟨left,right⟩ := range
  rcases stock.mark with eq|⟨home,mark⟩
  · apply gap.2 y z _ _ hit
    · rify at stamp eq right pos ⊢;linarith only [stamp,eq,right,pos]
    rw [←eq,←stamp]
    exact add_le_add left wide
  have survey : Survey j o w q := fun k on => ⟨seed.window.clear q endAt (pq.trans le_self_add) k on,floor,span⟩
  have ready : w+j.s.high < z := by
    rify at openAt left stamp pos ⊢
    linarith only [openAt,left,stamp,pos]
  have early : z+57031*j.s.high ≤ q := by
    rify at right stamp pos ⊢
    linarith only [right,stamp,pos]
  exact wideRange j (Sprout.funds j) survey home mark ready early hit near


theorem moved (birth : j.startBirth) (gap : AfterGap (g:=g) j o x b)
    (stock : LastStock (g:=g) j o b t q n) (first : q ≤ v)
    (endAt : v ≤ q+9000000000*j.s.high) (last : v ≤ t)
    (on : i < j.s.Q) (close : |(i:ℤ)-n| ≤ 64)
    (mem : belonging j.A o (pitch j o i) v) : posAge j (pitch j o i) v ≤ 1000000000000 := by
  have date := seed.date
  have floor := seed.floor
  have start := seed.ready
  obtain ⟨stamp,_,bill,_⟩ := stockDates stock date
  have warm : 2*j.s.high ≤ w := floor.trans (le_self_add.trans start.le)
  have ok : 100000*j.s.high ≤ q := (mul_le_mul_of_nonneg_right
    (by norm_num : (100000:Time) ≤ 100002) zero_le).trans (le_add_self.trans stamp)
  obtain ⟨u,sum⟩ := exists_add_of_le ok
  rw [add_comm] at sum
  have wu : w ≤ u := le_of_add_le_add_right
    ((add_le_add_right (mul_le_mul_of_nonneg_right
      (by norm_num : (100000:Time) ≤ 100002) zero_le) _).trans (stamp.trans sum.le))
  have elapsed : v ≤ u+10000000000*j.s.high := by
    apply endAt.trans
    rw [sum,add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have read : StockRead (g:=g) j o u v := by
    refine ⟨birth,seed.coverage wu last,warm.trans wu,elapsed,?_,?_⟩
    · apply elapsed.trans
      rw [reachSpan]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast
        (show 10000000000 ≤ 10000000*j.s.Q by have := stockWidth j; omega)) zero_le) _
    intro y z range member
    obtain ⟨k,site,rfl⟩ := Cradle.Splice.spot member
    exact (seed.young (wu.trans range.1) (range.2.trans last)
      ((range.2.trans endAt).trans_lt bill) site member).trans_le (by have := Cradle.Glass.half j.s;omega)
  refine ageTrace read mem on (le_self_add.trans (sum.ge.trans first)) ?_
  intro y near z range
  apply seed.emptyWing stock gap (first.trans last) sum.symm _ range
  have bound : |pitch j o i-pitch j o n| ≤ 64*(j.s.B:ℤ) := by
    rw [show pitch j o i-pitch j o n = ((i:ℤ)-n)*j.s.B from by
      unfold pitch Nineteen.place;ring,abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ j.s.B)]
    exact mul_le_mul_of_nonneg_right close (by positivity)
  refine (abs_sub_le _ (pitch j o i) _).trans ((add_le_add near bound).trans ?_)
  rw [←add_mul]
  norm_num

theorem sideAge (start : j.startBirth) (gap : AfterGap (g:=g) j o x b)
    (stock : LastStock (g:=g) j o b t q n) (W : Extended (g:=g) j o (q+1) t)
    (early : q+1+6600000000*j.s.high ≤ v)
    (late : v ≤ q+1+3000000000000*j.s.high) :
    ∃ k < j.s.Q, 4*posAge j (pitch j o k) v + 8000000000048 ≤ j.s.Q := by
  obtain ⟨i,on,close,D,way⟩ := wingAt j o stock.site
  let z := q+1+6600000000*j.s.high
  let y := pitch j o i
  have first : q+1 ≤ z := le_self_add
  have last := late.trans W.horizon
  have same (l) (e : l ∈ Set.Icc z v) : belonging j.A o y l :=
    (W.side ⟨e.1,e.2.trans late⟩ way).1
  have unit : 1 ≤ j.s.high := by
    unfold Level.high
    exact_mod_cast (show 1 ≤ Eleven.upper j.s.plan.R j.s.n from
      (scales_pos j.s.plan.large j.s.n).2.2)
  have ready : z ≤ q+9000000000*j.s.high := by
    unfold z
    rw [add_assoc]
    apply add_le_add_right
    refine (add_le_add_left unit _).trans ?_
    rw [←one_add_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
  have age := seed.moved start gap stock (le_self_add.trans first)
    ready (early.trans last) on close (same z ⟨le_rfl,early⟩)
  have limit : v ≤ q+1+3014000000000*j.s.high := late.trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  have lane := W.throughout on first early limit
  have run := lane.run le_rfl early le_rfl (fun s h => (same s h).2)
  have drift := j.body_drift run (n:=3000000000000) (by
    rw [Nat.cast_ofNat]
    exact late.trans (add_le_add_left first _))
    (fun s h => W.young s ⟨first.trans h.1,h.2.trans limit⟩ _ (same s h))
  change posAge j (pitch j o i) v ≤ posAge j (pitch j o i) z + 2*3000000000000+2 at drift
  refine ⟨i,on,?_⟩
  have width := stockWidth j
  omega

end OpenRow


namespace OpenRow
variable (seed : OpenRow j o p b t a w dye)
include seed

theorem late : 4*j.s.high < b :=
  (le_add_self.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (by norm_num : (4:Time) ≤ 267) zero_le) a)).trans_lt
    (seed.ready.trans_le (le_self_add.trans seed.date.le))

theorem settling (start : j.startBirth) (owner : LastOwner (g:=g) j o x b t)
    (row : cohort j.r j.h o t) (stock : LastStock (g:=g) j o b t q n)
    (long : w+(j.s.compute:Time)*j.s.low ≤ t) :
    ∃ v, b ≤ v ∧ v+900000000001*j.s.high ≤ q+1+3000000000000*j.s.high ∧
      v+900000000001*j.s.high < w+(j.s.compute:Time)*j.s.low ∧ Settling (g:=g) j o v := by
  have date := seed.date
  have before : w ≤ b := le_self_add.trans date.le
  have late := seed.late
  have unit : 1 ≤ j.s.high := by
    unfold Level.high
    exact_mod_cast (show 1 ≤ Eleven.upper j.s.plan.R j.s.n from
      (scales_pos j.s.plan.large j.s.n).2.2)
  have margin := (pays stock date).2.2.1
  have ready : q+1+3014000000000*j.s.high < w+(j.s.compute:Time)*j.s.low := by
    apply lt_of_le_of_lt _ margin
    rw [add_assoc]
    apply add_le_add_right
    refine (add_le_add_left unit _).trans ?_
    rw [←one_add_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
  have window : Extended (g:=g) j o (q+1) t := by
    refine ⟨seed.coverage (before.trans (stock.after.trans le_self_add)) le_rfl,row,late.le.trans (stock.after.trans le_self_add),stock.stop,
      ready.le.trans long,?_⟩
    intro z range y present
    obtain ⟨k,ok,rfl⟩ := Cradle.Splice.spot present
    have prior := range.2.trans_lt ready
    have low := seed.young
      (before.trans (stock.after.trans (le_self_add.trans range.1))) (prior.le.trans long)
      prior ok present
    have := Cradle.Glass.half j.s
    omega
  obtain ⟨v,first,stop,full⟩ := Spine.Passage.Chain.body window
  have bv := stock.after.trans (le_self_add.trans (le_self_add.trans first))
  have soon := stop.trans_lt ((add_le_add_right (mul_le_mul_of_nonneg_right
    (by norm_num) zero_le) _).trans_lt ready)
  exact ⟨v,bv,stop,soon,full,
    seed.sideAge start owner.1 stock window first (le_self_add.trans stop)⟩

end OpenRow


theorem OpenRow.settledFrom (seed : OpenRow j o p b t a w dye) (start₀ : j.startBirth) (owner : LastOwner (g:=g) j o x b t)
    (row₀ : cohort j.r j.h o t) (stock : LastStock (g:=g) j o b t q n)
    (long : w+(j.s.compute:Time)*j.s.low ≤ t) (dry : ∀ {v : Time}, p ≤ v → v ≤ t → Nineteen.reserve j.s j.L j.h o v) :
    ∃ k, b ≤ k ∧ k ≤ q+1+3000000000000*j.s.high ∧
      k < w+(j.s.compute:Time)*j.s.low ∧ candidate j.r j.h o k ∧ patient j.r j.h o k := by
  obtain ⟨v,start,limit,soon,band⟩ := seed.settling start₀ owner row₀ stock long
  have stop := soon.le.trans long
  have wb := le_self_add.trans seed.date.le
  have warm := seed.ready
  have floor := seed.floor
  have past := seed.start.trans (le_self_add.trans (warm.le.trans (wb.trans start)))
  have pos := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have middle : j.s.Q/2 < j.s.Q := by have := (stages j.s).1;omega
  let endAt := v+900000000001*j.s.high
  obtain ⟨row,i,site,young⟩ := band
  have room : v ≤ endAt := le_self_add
  have base : w ≤ v := wb.trans start
  have lowStart := row v ⟨le_rfl,room⟩
  have near := pitch_distance (n:=j.s.Q/2) lowStart.2.1 site _ middle (by omega) (by omega)
  obtain ⟨y,early,late,cand,_⟩ := Stage.WindowCost.LiveWindow.stamp
    (j:=j) (dry (past.trans le_self_add) stop) (row _ ⟨room,le_rfl⟩)
  have margin : v+settleSpan j.s ≤ y := by
    apply le_of_add_le_add_right
    refine le_trans ?_ late.le
    rw [add_assoc]
    refine add_le_add le_rfl ((add_le_add (settle_cap j.s) le_rfl).trans ?_)
    rw [←add_one_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
  refine ⟨y,start.trans (le_self_add.trans margin),early.trans limit,early.trans_lt soon,cand,?_⟩
  intro h hy bound
  have vh := le_of_add_le_add_right (margin.trans bound)
  have hEnd := hy.trans early
  refine ⟨row h ⟨vh,hEnd⟩,?_⟩
  let x := pitch j o (j.s.Q/2)
  have seen : Seventeen.MemberRun j.A x v h := by
    refine ⟨j.ground,vh,fun u range => ((row u ⟨range.1,range.2.trans hEnd⟩).2.2 _ middle).2,?_⟩
    intro u range
    have aw : a ≤ w := le_self_add.trans warm.le
    have area : Search j.s j.L j.h x u u :=
      ⟨seed.window.clear u ((range.2.trans hEnd).trans stop) ((past.trans range.1).trans le_self_add) _ middle,
        floor.trans (aw.trans (base.trans range.1)),le_self_add⟩
    exact (j.see area (by simp) le_rfl le_rfl u le_rfl (lt_add_of_pos_right _ pos)).2
  have drift := j.body_drift seen (n:=900000000001) (by simpa only [Nat.cast_ofNat] using hEnd) (by
    intro y when
    have late := when.2.trans hEnd
    have age := seed.young (base.trans when.1)
      (late.trans stop) (late.trans_lt soon) middle (Sprout.stamped (row y ⟨when.1,late⟩).cohort middle)
    change posAge j x y < j.s.U-1
    exact age.trans_le (by have := Cradle.Glass.half j.s;omega))
  change posAge j x h ≤ posAge j x v + 2*900000000001 + 2 at drift
  change posAge j x v ≤ posAge j (pitch j o i) v + j.s.Q/2 at near
  change 4*posAge j x h ≤ 3*j.s.Q
  omega

/-- **A new row takes its first snapshot within one lower cycle.** -/
theorem OpenSource.occupied (src : OpenSource j o p x b t) (init : j.startBirth) (row : cohort j.r j.h o t)
    (reserve : ∀ {v : Time}, p ≤ v → v ≤ t → Nineteen.reserve j.s j.L j.h o v)
    (long : b+(j.s.compute:Time)*j.s.low ≤ t+1033*(j.s.Q:Time)*j.s.high) : ∃ c, b ≤ c ∧ c < t ∧ captures j.r j.h o c := by
  obtain ⟨a,w,dye,seed,_⟩ := src.datedSource
  obtain ⟨q,n,stock⟩ := src.lastStock row seed.late
  have long' : w+(j.s.compute:Time)*j.s.low ≤ t := by
    rw [←seed.date,add_right_comm w] at long
    exact le_of_add_le_add_right long
  obtain ⟨k,bk,limit,soon,candidate,full⟩ := seed.settledFrom init src.owner row stock long' reserve
  have cost : attribSpan j.s ≤ j.s.next.high :=
    le_add_self.trans (history_paid (Sprout.funds j))
  have next : reachSpan j.s ≤ j.s.next.high :=
    le_self_add.trans ((inside_full j.s).trans cost)
  have budget : k ≤ b+j.s.next.high := by
    apply (limit.trans (stockEnd stock)).trans
    apply add_le_add_right
    refine le_trans ?_ next
    unfold reachSpan
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) zero_le
  obtain ⟨c,bc,ck,cap⟩ := relativeCapture src.owner bk budget candidate full
  exact ⟨c,bc,ck.trans_lt (soon.trans_le long'),cap⟩

end
end Gacs.Paper.Frontier.Cradle.Glass
#print axioms Gacs.Paper.Frontier.Cradle.Glass.OpenSource.occupied
