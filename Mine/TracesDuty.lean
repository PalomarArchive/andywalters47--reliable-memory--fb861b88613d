module

public import Gacs.Paper.S17.Relight.BandWait
public import Gacs.Paper.S17.Relight.ScarBids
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

/-! One turn of service on its own window. The lab's donor checks are stated for all turns of a sweep
on one calendar. Here the same proofs are run for a single donor over any 2174 dwells [c,g], so nothing
is asked of the other pitches of the opening. -/

@[expose] public section

namespace Gacs.Paper.Seventeen
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section
open Fifteen (Scene Ground atCell)
open Gap15 (Protocol ClearClock near loadAt)
variable {s : Level} {S D : Type} {A : Scene s S D} {b c g u v : Time} {f : Gap15.Fields A}
  {w : Purging A} {o : ℤ} {rim : Rims s} {i : ℕ}

/-- The donor at point i, its 21 rear links and its open front, over [c,g]. -/
structure SoloDuty (f : Gap15.Fields A) (portal : Portal s A.M) (o : ℤ) (rim : Rims s) (i : ℕ)
    (c g : Time) where
  ground : Ground A
  act : Protocol f
  delay : ℕ
  clock : ClearClock f delay
  life : LifeRules A act.kill
  actor : ∀ z, (portal.repair z).toActor = A.F z
  turn : i < rim.length
  long : c+2174*A.M.P.upper = g
  aligned : ∀ k < s.Q, ∀ t ∈ Set.Icc c g, member A (baseAt A o k) t →
    (A.F (A.h (baseAt A o k) t)).addr.val = (k:ℤ)
  inspect : ∀ n < delta, ∀ t ∈ Set.Icc c g, guard A.M A.h (baseAt A o (rim.behind i n)) t true
  unpaired : ∀ t ∈ Set.Icc c g, ¬paired (repairCells (localView portal A.h (rim.point A o i) t)) rim.rightward
  behind : ∀ t ∈ Set.Icc c g, ∀ n < delta, rearRow A o rim i n t
  last : (∀ t ∈ Set.Icc c g, rearLast A o rim i t) ∨
    ∀ t ∈ Set.Icc c g,
      delta < ((portal.repair (A.h (rim.point A o i) t)).depth (!rim.rightward)).val

namespace SoloDuty
variable {portal : Portal s A.M} (k : SoloDuty f portal o rim i c g)
include k

omit k in
theorem site : baseAt A o (rim.behind i 0) = rim.point A o i := by
  simp [Rims.behind,Rims.point,baseAt]

theorem member_life : MemberRun A (rim.point A o i) c g := by
  refine ⟨k.ground,k.long ▸ le_self_add,fun t h => ?_,fun t h => ?_⟩
  · have := (k.behind t h 0 (by decide)).1
    rwa [site] at this
  have := k.inspect 0 (by decide) t h
  rwa [site] at this

theorem exposed_turn (h : b ∈ Set.Icc c g) : anyExposed (readAt f (rim.point A o i) b) := by
  have active := k.member_life.live b h
  have move := rim.can_aim k.turn (atCell A ⟨rim.point A o i,b⟩)
    (k.aligned _ (rim.on_grid k.turn) b h active) active
  by_contra closed
  have siblings₀ := heardSibling active (fun q => move.2 (Or.inl ⟨active,q⟩)) closed
  exact k.unpaired b h (actual_pair k.actor k.ground (k.member_life.tests b h)
    (j:=rim.rightward) siblings₀).1

theorem donor (fast : priorityKill f w) (l : c+A.M.P.upper ≤ b) (e : b ≤ c+1906*A.M.P.upper) :
    let y := f.repair (A.h (rim.point A o i) b)
    y.healing.val < healSpan ∧ y.decaying = false ∧
      ¬(y.doomed = true ∧ s.U - 2*s.Q < y.age.val) := by
  apply k.member_life.free k.clock (fun _ h => k.exposed_turn h) fast l
  rw [←k.long,show c+2174*A.M.P.upper = c+1906*A.M.P.upper+268*A.M.P.upper by ring]
  exact add_le_add e (mul_le_mul_of_nonneg_right (by norm_num) zero_le)

/-- Every member behind the donor is tested and braced on both sides. The last one
may instead be the rear end of the colony. -/
theorem line_braced {n : ℕ} (short : n < delta)
    (far : ∀ t ∈ Set.Icc c g, rearLast A o rim i t) (h : b ∈ Set.Icc c g) :
    member A (baseAt A o (rim.behind i (n+1))) b ∧
      guard A.M A.h (baseAt A o (rim.behind i (n+1))) b true ∧
      braced (neighborsAt A (baseAt A o (rim.behind i (n+1))) b) := by
  obtain ⟨x₀,y₀,reach,link⟩ := k.behind b h n short
  have stop := far b h
  have check : guard A.M A.h (baseAt A o (rim.behind i (n+1))) b true := by
    rcases Nat.lt_or_ge (n+1) delta with q|q
    · exact k.inspect (n+1) q b h
    · rw [show n+1 = delta by omega]
      exact stop.1
  have next : (rim.behind i (n+1):ℤ) ≠ endAddr s (!rim.rightward) →
      rearRow A o rim i (n+1) b := by
    intro inner
    rcases Nat.lt_or_ge (n+1) delta with q|q
    · exact k.behind b h (n+1) q
    · have eq : n+1 = delta := by omega
      rw [eq] at inner ⊢
      exact stop.2 inner
  have back : near A (baseAt A o (rim.behind i (n+1))) (!(!rim.rightward)) =
      baseAt A o (rim.behind i n) := by
    have q := Gap15.back_site A (baseAt A o (rim.behind i n)) (!rim.rightward)
    rw [reach] at q
    exact q
  refine ⟨y₀,check,braced_of_links k.ground check ?_⟩
  intro j
  by_cases dir : j = !rim.rightward
  · subst j
    by_cases inner : (rim.behind i (n+1):ℤ) = endAddr s (!rim.rightward)
    · right
      have iq := rim.enough k.turn (Nat.succ_le_of_lt short)
      have id₀ := k.aligned _ iq b h y₀
      have pos := (stages s).1
      rw [endCell,index,id₀,inner,Int.emod_eq_of_lt (by unfold endAddr; split <;> omega)
        (by unfold endAddr; split <;> omega)]
    · obtain ⟨_,w₀,reach₀,link₀⟩ := next inner
      exact .inl ⟨link₀,by rw [reach₀]; exact w₀⟩
  have dir' : j = !(!rim.rightward) := by
    cases m : rim.rightward <;> cases j <;> simp [m] at dir ⊢
  rw [dir']
  left
  refine ⟨?_,by rw [back]; exact x₀⟩
  unfold Gap15.neighborsAt
  rw [back]
  unfold Gap15.neighborsAt at link
  rw [reach] at link
  exact Thirteen.swap _ _ _ link

/-- From the second upper period no member behind the donor announces its own death. -/
theorem awake {n : ℕ} (short : n < delta)
    (far : ∀ t ∈ Set.Icc c g, rearLast A o rim i t) (l : c+2*A.M.P.upper ≤ b) (e : b ≤ g) :
    (A.F (A.h (baseAt A o (rim.behind i (n+1))) b)).dying.self = false :=
  awake_of_braced k.life k.ground
    (fun _ lo hi => k.line_braced short far ⟨lo,hi.trans e⟩) l le_rfl

theorem rear_between (far : ∀ t ∈ Set.Icc c g, rearLast A o rim i t)
    (start : c+2*A.M.P.upper ≤ u) (stop : v ≤ g) :
    Backing portal A.h (rim.point A o i) (!rim.rightward) u v := by
  have sees (t) (l : u ≤ t) (h : t ≤ v) : t ∈ Set.Icc c g :=
    ⟨(le_self_add.trans start).trans l,h.trans stop⟩
  refine ⟨fun n => baseAt A o (rim.behind i n),site,?_⟩
  intro n short
  have iq := rim.enough k.turn short.le
  refine ⟨⟨k.ground.tests,k.ground.regular.right,k.ground.regular.finite,
    fun b l h => (k.ground.letters _ (k.behind b (sees b l h) n short).2.2.2.1).1,
    fun b l h => k.inspect n short b (sees b l h)⟩,?_⟩
  intro b l h
  obtain ⟨active,_,same,paired₀⟩ := k.behind b (sees b l h) n short
  obtain ⟨pair,read⟩ := actual_pair k.actor k.ground (k.inspect n short b (sees b l h)) paired₀
  rw [same] at read
  refine ⟨lends_of_awake k.actor ⟨pair,?_⟩ read
    (k.awake short far (start.trans l) (h.trans stop)),read⟩
  have id₀ := k.aligned _ iq b (sees b l h) active
  change ¬endCell (!rim.rightward) (portal.repair (A.h _ _)).toActor.toHead
  rw [k.actor,endCell,index,id₀,Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast iq)]
  exact rim.open_rear k.turn short

/-- The donor observes its rear at each date. -/
theorem rear_seen (h : b ∈ Set.Icc c g) :
    observesRear (localView portal A.h (rim.point A o i) b) (!rim.rightward) := by
  have short : 0 < delta := by decide
  have iq := rim.enough k.turn short.le
  obtain ⟨active,_,_,paired₀⟩ := k.behind b h 0 short
  obtain ⟨pair,_⟩ := actual_pair k.actor k.ground (k.inspect 0 short b h) paired₀
  have id₀ := k.aligned _ iq b h active
  have all : observesRear (localView portal A.h (baseAt A o (rim.behind i 0)) b)
      (!rim.rightward) := by
    refine ⟨pair,?_⟩
    change ¬endCell (!rim.rightward) (portal.repair (A.h _ _)).toActor.toHead
    rw [k.actor,endCell,index,id₀,Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast iq)]
    exact rim.open_rear k.turn short
  rwa [site] at all

/-- The donor's stored depth passes the test from 44 upper periods on: either through
its lending rear line, or because it is known directly. -/
theorem deep (write : WritesFace portal) (l : c+2*A.M.P.upper+42*A.M.P.upper ≤ b) (e : b ≤ g) :
    delta < ((portal.repair (A.h (rim.point A o i) b)).depth (!rim.rightward)).val := by
  rcases k.last with far|known
  · exact (k.rear_between far (u:=c+2*A.M.P.upper) (v:=g) le_rfl le_rfl).deep write l e
  exact known b ⟨(le_self_add.trans le_self_add).trans l,e⟩

theorem rear_pair (h : b ∈ Set.Icc c g) :
    let x := rim.point A o i
    let j := !rim.rightward
    let y := near A x j
    supportsAt (neighborsAt A x b) j ∧ member A y b ∧
    guard A.M A.h y b true ∧ braced (neighborsAt A y b) := by
  have p := k.behind b h 0 (by decide)
  have q₀ := k.behind b h 1 (by decide)
  unfold rearRow at p q₀
  rw [site] at p
  obtain ⟨x₀,y₀,reach,link⟩ := p
  have done := sibling_support k.ground (k.member_life.tests b h) link (by rwa [reach])
  have check := k.inspect 1 (by decide) b h
  dsimp only
  rw [reach]
  refine ⟨done,y₀,check,?_⟩
  have back := Gap15.back_site A (rim.point A o i) (!rim.rightward)
  change near A (near A (rim.point A o i) (!rim.rightward)) (!(!rim.rightward)) = _ at back
  rw [reach] at back
  intro j
  left
  by_cases dir : j = !rim.rightward
  · subst j
    exact sibling_support k.ground check q₀.2.2.2 (by rw [q₀.2.2.1]; exact q₀.2.1)
  have dir' : j = !(!rim.rightward) := by
    cases m : rim.rightward <;> cases j <;> simp [m] at dir ⊢
  rw [dir']
  apply sibling_support k.ground check
  · unfold Gap15.neighborsAt
    rw [back]
    unfold Gap15.neighborsAt at link
    rw [reach] at link
    exact Thirteen.swap _ _ _ link
  rwa [back]

theorem rear_clear (watch : liveWatch A) (l : c+4*A.M.P.upper ≤ b) (e : b ≤ g) :
    (A.F (A.h (rim.point A o i) b)).dying.side (!rim.rightward) = false := by
  let x := rim.point A o i
  let j := !rim.rightward
  let y := near A x j
  have life : MemberRun A y c g :=
    ⟨k.ground,k.member_life.first,fun _ h => (k.rear_pair h).2.1,
      fun _ h => (k.rear_pair h).2.2.1⟩
  have near₀ := k.member_life
  rw [show (4:Time)=2+2 by norm_num, add_mul,←add_assoc] at l
  obtain ⟨u,au,ub,lag,w₀⟩ := face_read near₀.run (le_self_add.trans l) e
  have u₁ := ub.trans e
  have read := (watch (atTime A.h u) x _ w₀ (near₀.active ⟨au.trans ub,e⟩) j).2
  have pairs := k.rear_pair ⟨au,u₁⟩
  have inView : (view A.M.L A.F A.M.B (atTime A.h u) x).adjacent j := pairs.1.1.1
  have seen := (location A.M.L A.F inView).2.2
  have present : ((view A.M.L A.F A.M.B (atTime A.h u) x).side j).kind ≠ .vac :=
    pairs.1.1.2.2.1.1
  rw [read,observeDeath,watchDying]
  dsimp only
  split
  · rw [seen]
    show (A.F (A.h y u)).dying.self = false
    obtain ⟨v,av,vu,_,w₁⟩ := face_read life.run (le_of_add_le_add_right (l.trans lag.le)) u₁
    have back := k.rear_pair ⟨av,vu.trans u₁⟩
    exact k.life.reset (atTime A.h v) y _ w₁ back.2.1 pairs.2.1 back.2.2.2
  contradiction

theorem safe_late (fast : priorityKill f w) (watch : liveWatch A)
    (reset : resetsTip f) (write : WritesFace portal)
    (l : c+46*A.M.P.upper ≤ b) (e : b ≤ c+1906*A.M.P.upper) :
    let y := f.repair (A.h (rim.point A o i) b)
    y.healing.val < healSpan ∧ y.decaying = false ∧
      ¬(y.doomed = true ∧ s.U - 2*s.Q < y.age.val) ∧
      y.dying.self = false ∧ y.dying.side (!rim.rightward) = false := by
  have more {q : Time} (hq : q ≤ 46) : c+q*A.M.P.upper ≤ b :=
    (add_le_add_right (mul_le_mul_of_nonneg_right hq zero_le) _).trans l
  have late : b ≤ g := e.trans (k.long ▸
    add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  obtain ⟨h₀,dead,old⟩ := k.donor fast (by simpa using more (q:=1) (by norm_num)) e
  refine ⟨h₀,dead,old,?_,?_⟩
  · rw [f.actor]
    have room : c+2*A.M.P.upper+42*A.M.P.upper+2*A.M.P.upper ≤ b := by
      rw [add_assoc,add_assoc,←add_mul,←add_mul]
      exact more (by norm_num)
    have run := k.member_life
    obtain ⟨u,au,ub,back,res⟩ := face_read run.run
      ((add_le_add_left (le_self_add.trans le_self_add) _).trans room) late
    have mature : c+2*A.M.P.upper+42*A.M.P.upper ≤ u :=
      le_of_add_le_add_right (room.trans back.le)
    have read := ub.trans late
    have depth := k.deep write mature read
    change delta < ((portal.repair _).toActor.depth _).val at depth
    rw [k.actor] at depth
    have ok := k.donor fast
      (((add_le_add_right (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 2)) _).trans
        le_self_add).trans mature)
      (ub.trans e)
    apply reset _ _ _ res (run.live _ ⟨au.trans ub,late⟩) (run.live _ ⟨au,read⟩) _
      (k.rear_pair ⟨au,read⟩).1 depth ok.2.1
    rw [←f.actor]
    exact ok.2.2
  rw [f.actor]
  exact k.rear_clear watch (more (by norm_num)) late

/-- The donor stands ready over the whole offer window of this turn. -/
theorem shoulder {z : Issuer s A.M} (fills : Fills A z portal) (fast : priorityKill f w)
    (watch : liveWatch A) (reset : resetsTip f) (write : WritesFace portal)
    (same : ∀ v, portal.repair v = f.repair v) :
    Shoulder portal A.h (rim.point A o i) (!rim.rightward) (c+4*A.M.P.upper)
      (stepEnd A (c+4*A.M.P.upper)) := by
  have fin : stepEnd A (c+4*A.M.P.upper) = c+1906*A.M.P.upper := by unfold stepEnd; ring
  have gf : stepEnd A (c+4*A.M.P.upper) ≤ g := by
    rw [fin,←k.long]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have run := k.member_life
  have date (t) (l : c+4*A.M.P.upper ≤ t) (h : t ≤ stepEnd A (c+4*A.M.P.upper)) :
      t ∈ Set.Icc c g := ⟨le_self_add.trans l,h.trans gf⟩
  have earned := rear_credit (p:=portal) (o:=o) (c:=c) (g:=g) k.ground k.actor k.turn k.aligned k.inspect k.behind
  have ready : ReadyCredit portal A.h (rim.point A o i) (c+4*A.M.P.upper)
      (stepEnd A (c+4*A.M.P.upper)) := by
    intro C write b low high edge
    exact earned C write b ((add_le_add_left le_self_add _).trans low) (high.trans gf) edge
  refine ⟨ready,⟨k.ground.tests,k.ground.regular.right,k.ground.regular.finite,
    fun t l h => (k.ground.letters _ (by
      rw [show (A.F (A.h (rim.point A o i) t)).kind = .member from run.live t (date t l h)]
      simp [Kind.live])).1,
    fun t l h => run.tests t (date t l h)⟩,?_,fun t l h => k.rear_seen (date t l h),?_,?_⟩
  · intro t l h
    refine k.deep write (le_trans ?_ l) (h.trans gf)
    rw [add_assoc,add_assoc,←add_mul,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  · intro t l h
    rw [Bool.not_not]
    exact k.unpaired t (date t l h)
  intro t l h
  have e := run.live t (date t (le_self_add.trans l) h)
  have kind : (portal.repair (A.h (rim.point A o i) t)).kind = .member := by rw [fills.kind]; exact e
  have addr : (portal.repair (A.h (rim.point A o i) t)).addr.val = rim.addr i := by
    have := k.aligned _ (rim.on_grid k.turn) t (date t (le_self_add.trans l) h) e
    rw [←k.actor] at this
    exact this
  have q := rim.can_aim k.turn _ addr kind
  have safe := k.safe_late fast watch reset write (b:=t)
    (le_trans (le_of_eq (by ring)) l) (h.trans_eq fin)
  rw [←same] at safe
  exact ⟨kind,by rw [Bool.not_not]; exact q.2,q.1,safe⟩
end SoloDuty
end
end Gacs.Paper.Seventeen
#print axioms Gacs.Paper.Seventeen.SoloDuty.shoulder
