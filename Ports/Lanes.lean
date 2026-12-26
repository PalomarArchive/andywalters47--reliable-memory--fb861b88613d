module

public import Wait.Window
public import Gacs.Paper.Frontier.DuetRetain

/-! CLAUDE_1, 24 December 2026. §§18, 19.5, 20.2. **The stored word stands through the whole work period.** A row that
captured a codeword off two short stretches keeps it in its utility bank, off the same stretches, at every date before
the end of Process: also while the program checks and rewrites the bank, and also if a strike falls meanwhile. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any
noncomputable section
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
open Legal Live.Parity
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow}
    {r k : Fin 3} {i : ℕ} {t v u : Time} {s : Six.Schedule e} {d f : ℕ} {scar : Fin 2 → ℕ} {z : j.U.S}

/-- Off two pairs of symbols the ink is the codeword of `z`. -/
def Spells (g : Goal) (j : Stage (Assembly.receiver.design g) g.val) (scar : Fin 2 → ℕ) (z : j.U.S) (x : Ribbon.Ink) : Prop :=
  ∀ p : Fin (checks j.s+8), Twenty.outside scar p.val →
    Ribbon.wordAt (checks j.s) (degree j.s (Ribbon.receiver305 g).degree) Slot.util x p =
      Ribbon.canonical (Ribbon.receiver305 g).scale z p

theorem Spells.conforms {x : Ribbon.Ink} (h : Spells g j scar z x) :
    Duet.conforms (s:=j.s) (Ribbon.receiver305 g).scale scar x := ⟨_,h⟩

/-- A letter which the decoder gives back: if it is vacant, it is the one vacancy. -/
def Solid (z : j.U.S) : Prop := z.2.1.kind = .vac → z = Upper.vacancy j.s.next (Upper.aux j.s (Ribbon.Solo j.s))

theorem Spells.read {x : Ribbon.Ink} (h : Spells g j scar z x) (clean : Solid z) :
    Ribbon.readBand ((Ribbon.receiver305 g).headerWidth j.n) Slot.util x = z := by
  refine Ribbon.repeatRead (s:=j.s) (Ribbon.receiver305 g).scale ((Ribbon.receiver305 g).headerWidth j.n) z x clean ?_
  refine burst_apart (β:=2) (t:=2) ⟨scar,?_⟩
  intro p ne
  by_contra miss
  exact ne (h p fun n q => miss ⟨n,q⟩)

theorem big_room (g : Goal) (j : Stage (Assembly.receiver.design g) g.val) : 400000000 ≤ j.s.plan.R :=
  (show 400000000 ≤ 2*SelfOrg.cost by decide).trans (Assembly.receiver.large g)

/-- Induct over the switches of a column. -/
theorem Column.stepped (c : Column e s i) (P : Time → Prop) (uv : u ≤ v) (date : e.u ≤ u)
    (vs : v < s.summit) (base : P u) (same : ∀ a b, j.h (point j e.y i) a = j.h (point j e.y i) b → P a → P b)
    (step : ∀ w q t, u ≤ q → q < t → t ≤ v → PhysicalRead j.A (point j e.y i) w t →
      j.h (point j e.y i) w = j.h (point j e.y i) q → P q → P t) : P v := by
  let x := point j e.y i
  let run := c.run.1.during date uv vs.le
  obtain ⟨l⟩ := PairGrid.build j.ground.regular.finite x x uv
  have each (n : ℕ) (bound : n ≤ l.n) : P (l.date n) := by
    induction n with
    | zero => rw [l.first]; exact base
    | succ n ih =>
      have prev := Nat.le_of_succ_le bound
      by_cases eq : j.h x (l.date (n+1)) = j.h x (l.date n)
      · exact same _ _ eq.symm (ih prev)
      obtain ⟨w,act,held⟩ := PairGrid.active (A:=j.A) l run bound eq
      exact step w _ _ (l.point prev).1 (l.strict n (n+1) (by omega) bound) (l.point bound).2.1 act held (ih prev)
  have good := each _ le_rfl
  rwa [l.last] at good

/-- One call of the local program, at any phase of the recheck: a rail told to be kept is kept, and during a tally the
checked bank takes the majority of the three checks. -/
theorem Column.call (c : Column e s i) {w q : Time} (date : e.u ≤ q) (qt : q < t) (ts : t < s.summit)
    (act : PhysicalRead j.A (point j e.y i) w t) (held : j.h (point j e.y i) w = j.h (point j e.y i) q)
    (hot : enter j.s ≤ heightAt j e.y i q) (cool : heightAt j e.y i q+1 < j.s.process) :
    (∀ idx, idx < 60 → sets ((localVisit j.s i).compute (Live.clock j.s (heightAt j e.y i q))) idx .keep →
        Serving.plane j e.y t i idx = Serving.plane j e.y q i idx) ∧
      ∀ h : Fin 6, Legal.ballot j.s h ≤ heightAt j e.y i q → heightAt j e.y i q < leave j.s h → ∀ lane,
        Serving.plane j e.y t i (Slot.box (bank h) lane) =
        Live.majority
          (Serving.plane j e.y q i (Slot.box (Slot.check 0) lane))
          (Serving.plane j e.y q i (Slot.box (Slot.check 1) lane))
          (Serving.plane j e.y q i (Slot.box (Slot.check 2) lane)) := by
  let A := Ribbon.receiver305 g
  let x := point j e.y i
  have room := big_room g j
  have on := c.on
  have date' : q ∈ Set.Ico e.u s.summit := ⟨date,qt.trans ts⟩
  have live : (j.cell (j.h x q)).2.kind = .member := c.run.1.live q ⟨date,date'.2.le⟩
  have kept : (j.cell (j.h x t)).2.kind = .member := c.run.1.live t ⟨date.trans qt.le,ts.le⟩
  have off : (A.frame.cell j.n (j.h x w)).2.core.val.age.val ≠ j.s.U-1 := by
    rw [held]
    have := (stages j.s).2
    change heightAt j e.y i q ≠ j.s.U-1
    omega
  obtain ⟨aux,adv,⟨head,old⟩,bits⟩ := Caller.Field.fullStep (n:=j.n) A act.called
    (show (j.cell (j.h x t)).2.kind.live by rw [kept];decide) off
  let z := Caller.Field.sampleAt A j e.y i w
  have face : z.center.head = Live.face (j.cell (j.h x q)).2 (Caller.bank A.frame j.n (j.h x q)).fresh := by
    rw [← held];exact head
  have sameMem : z.center.old = Caller.bank A.frame j.n (j.h x q) := by rw [← held];exact old
  have now : z.center.head.age = heightAt j e.y i q := by rw [face];rfl
  have pos : z.center.head.addr = i := by rw [face];exact c.position date'
  have reply (idx : ℕ) (small : idx < 60) (cmd : Act)
      (work : sets ((localVisit j.s i).compute (Live.clock j.s (heightAt j e.y i q))) idx cmd) :
      Serving.plane j e.y t i idx = actBit (Live.Caller.PulseIO.operand z) (z.center.old.narrow idx) cmd := by
    have step := Legal.assigned (k:=idx) (s:=j.s) z adv aux
      (by rw [face];exact decide_eq_true live) (by rw [now];exact (Nat.le_add_right _ _).trans hot)
      (by rw [now];exact cool) (Or.inl small) (cmd:=cmd) (by rw [now,pos];exact work)
    exact (bits _ (small.trans_le (by decide))).trans step
  have keep (idx : ℕ) (small : idx < 60)
      (work : sets ((localVisit j.s i).compute (Live.clock j.s (heightAt j e.y i q))) idx .keep) :
      Serving.plane j e.y t i idx = Serving.plane j e.y q i idx := by
    refine (reply idx small _ work).trans ?_
    rw [sameMem]; rfl
  refine ⟨keep,fun h due before lane => ?_⟩
  have work (l : ℕ) (cmd : Act) (w : sets (tally (bank h) (Slot.check 0)) (Slot.box l lane) cmd) :
      sets ((localVisit j.s i).compute (Live.clock j.s (heightAt j e.y i q))) (Slot.box l lane) cmd := by
    rw [votes i room due before];exact w
  have read (v : Fin 3) :
      Live.Caller.PulseIO.operand z (none,Slot.box (Slot.check v.val) lane) =
        Serving.plane j e.y q i (Slot.box (Slot.check v.val) lane) := by
    have cost : Slot.check v.val < 30 := by unfold Slot.check;omega
    have small : bank h ≤ 3 := (Systematic.source_limits _).2
    have has := railLow cost lane
    have mem := work _ _ (tallySpare (show Slot.check v.val ≠ bank h by unfold Slot.check;omega) lane)
    rw [← keep _ has mem]
    refine (Live.Caller.PulseIO.ground z (Or.inl has) rfl).trans ?_
    exact (reply _ has _ mem).symm
  refine (reply _ (railLow (bank_small h) lane) _ (work _ _ (tallyVote h lane))).trans ?_
  exact (congrArg₂ (fun x y => Live.majority x y
    (Live.Caller.PulseIO.operand z (none,Slot.box (Slot.check 2) lane))) (read 0) (read 1)).trans
      (congrArg (Live.majority _ _) (read 2))

/-- From the first call with age `d` on, a rail which no job of the ages passed writes is unchanged at any date. -/
theorem Column.stay {idx : ℕ} (c : Column e s i) (first : Beat e s i d u) (uv : u ≤ v) (vs : v < s.summit)
    (early : enter j.s ≤ d) (late : heightAt j e.y i v+1 < j.s.process) (low : idx < 60)
    (ops : ∀ z, d ≤ z → z ≤ heightAt j e.y i v → sets ((localVisit j.s i).compute (Live.clock j.s z)) idx .keep) :
    Serving.plane j e.y v i idx = Serving.plane j e.y u i idx := by
  refine c.stepped (fun t => Serving.plane j e.y t i idx = Serving.plane j e.y u i idx) uv first.date.1 vs rfl
    (fun a b eq h => (congrArg (Caller.Field.pin (Ribbon.receiver305 g) j idx) eq).symm.trans h) ?_
  intro w q t uq qt tv act held old
  have date : q ∈ Set.Ico e.u s.summit := ⟨first.date.1.trans uq,(qt.trans_le tv).trans vs⟩
  have hot : d ≤ heightAt j e.y i q :=
    first.age.ge.trans (c.mono first.date (early.trans_eq first.age.symm) uq date.2.le)
  have top := c.mono date (early.trans hot) (qt.le.trans tv) vs.le
  exact ((c.call date.1 qt (tv.trans_lt vs) act held (early.trans hot) (by omega)).1 idx low (ops _ hot top)).trans old

/-- The rails which one recheck leaves alone. -/
theorem spared_op {l n : ℕ} (h : Fin 6) (on : i < j.s.Q) (lane : Bool)
    (low : cycleAt j.s h ≤ n) (high : n < leave j.s h) (fit : l < 30) (ordinary : l ≠ Slot.decoded)
    (source : l = bank h → n < Legal.ballot j.s h)
    (checks : ∀ v : Fin 3, l = Slot.check v.val → Legal.stored j.s h v ≤ n) :
    sets ((localVisit j.s i).compute (Live.clock j.s n)) (Slot.box l lane) .keep := by
  have room := big_room g j
  by_cases done : Legal.ballot j.s h ≤ n
  · rw [votes i room done high]
    exact tallySpare (fun eq => (source eq).not_ge done) lane
  rcases checkCall i room low (not_le.mp done) with rest | ⟨t,decode⟩ | ⟨v,encode⟩
  · rw [rest]; exact setsOfSilent noJob
  · rw [decode];exact decodeSpare (Ribbon.receiver305 g) j h on fit ordinary lane
  rw [encode]
  apply encodeSpare (Ribbon.receiver305 g) j v on fit lane
  by_cases diff : l = Slot.check v.val
  · have charge := checks v diff
    unfold Legal.stored pulseStart Pulse.endAge at charge
    right
    change 2*j.s.Q + 3*(Legal.shape j.s v).duration ≤ n - writeAge j.s h v
    omega
  exact Or.inl diff

/-- The checks of the surviving columns agree with the word during the whole tally. -/
theorem Shield.checked {h : Fin 6} (protect : Shield e s scar) (cap : captures j.r j.h e.y e.u)
    (util : bank h = Slot.util) (reads : TruthAt e s h)
    (p : Fin (checks j.s+8)) (away : Twenty.outside scar p.val)
    (l : Fin (RS.width (degree j.s (Ribbon.receiver305 g).degree)))
    (date : t ∈ Set.Ico e.u s.summit)
    (due : Legal.ballot j.s h ≤ heightAt j e.y (posAt j.s (Ribbon.receiver305 g).degree p l) t)
    (before : heightAt j e.y (posAt j.s (Ribbon.receiver305 g).degree p l) t < leave j.s h) :
    Live.majority
      (Serving.plane j e.y t (posAt j.s (Ribbon.receiver305 g).degree p l) (Slot.box (Slot.check 0) (laneAt j.s p)))
      (Serving.plane j e.y t (posAt j.s (Ribbon.receiver305 g).degree p l) (Slot.box (Slot.check 1) (laneAt j.s p)))
      (Serving.plane j e.y t (posAt j.s (Ribbon.receiver305 g).degree p l) (Slot.box (Slot.check 2) (laneAt j.s p))) =
      rebuilt e p l := by
  let A := Ribbon.receiver305 g
  have c := protect.column cap p away l
  let lane := laneAt j.s p
  obtain ⟨skip,good⟩ := twoChecks g s h
  refine Ribbon.voted
    (fun k => Serving.plane j e.y t _ (Slot.box (Slot.check k.val) lane)) _ skip ?_
  intro k ok
  obtain ⟨a⟩ := good k ok
  have vote := single g e.y h k a.deck a.dates
  dsimp only at vote
  rw [reads k a] at vote
  have row := congrFun (congrFun vote p) l
  have small : Slot.check k.val < 30 := by unfold Slot.check;omega
  have own : Pulse.own (Slot.box (Slot.check k.val) lane) := Or.inl (railLow small lane)
  rw [digit,Serving.snap,ite_eq_left own] at row
  have last := (endBounds j.s h (big_room g j)).2.2
  have order : Legal.stored j.s h k ≤ Legal.ballot j.s h := (storedBy (Ribbon.receiver305 g) j h k).2
  have start : cycleAt j.s h ≤ Legal.stored j.s h k := by
    rw [Legal.stored,pulseStart,Pulse.endAge,Legal.adjacent]
    simp only [startRead];omega
  have beat := (a.beats c.on).2
  have hot : enter j.s ≤ Legal.stored j.s h k := (Nat.le_add_right _ _).trans start
  have small' : bank h ≤ 3 := (Systematic.source_limits _).2
  refine Eq.trans (c.stay beat (beat.before c hot date (order.trans due)) date.2 hot (by omega)
    (railLow small lane) fun n lo hi => ?_) row
  refine spared_op h c.on lane (start.trans lo) (hi.trans_lt before) small
    (by unfold Slot.check Slot.decoded;omega) (by intro eq;unfold Slot.check at eq;omega) ?_
  intro w eq
  have both : k = w := Fin.ext (by unfold Slot.check at eq;omega)
  rw [← both]; exact lo

theorem Spells.rebuilt (code : Spells g j scar z (oldAt e)) (clean : Solid z) :
    rebuilt e = Ribbon.canonical (Ribbon.receiver305 g).scale z :=
  congrArg (Ribbon.canonical (s:=j.s) (Ribbon.receiver305 g).scale) (code.read clean)

/-- At the start of each of the six rechecks the bank still holds the captured codeword. -/
theorem Shield.cycles (protect : Shield e s scar) (cap : captures j.r j.h e.y e.u)
    (code : Spells g j scar z (oldAt e)) (clean : Solid z) (h : Fin 6) :
    CarriesAt e s scar (cycleAt j.s h) (Ribbon.canonical (Ribbon.receiver305 g).scale z) := by
  have one := protect.firstRewrite cap code.conforms
  rw [code.rebuilt clean] at one
  intro p away l i t beat
  by_cases four : h.val ≤ 4
  · have c := protect.column cap p away l
    refine (c.intake (laneAt j.s p) (n:=h.val) four beat).trans ?_
    have a := congrFun (code p away) l
    rw [digit] at a
    exact (Caller.link (Ribbon.receiver305 g).frame j.n (block j.s j.L j.h e.y e.u) _ c.on _).symm.trans a
  have eq : h = 5 := Fin.ext (show h.val = 5 by omega)
  have edge : cycleAt j.s h = leave j.s 4 := by
    rw [eq]
    simp only [leave,cycleAt,show (4 : Fin 6).val = 4 from rfl,show (5 : Fin 6).val = 5 from rfl]
    omega
  exact one p away l t (edge ▸ beat)

/-- **The stored word stands.** At every date before the end of Process, each column off the scar holds its symbol of
the captured codeword, whatever the phase of the program, and also if the strike falls on the row meanwhile. -/
theorem Shield.stands (protect : Shield e s scar) (cap : captures j.r j.h e.y e.u)
    (code : Spells g j scar z (oldAt e)) (clean : Solid z)
    (p : Fin (checks j.s+8)) (away : Twenty.outside scar p.val)
    (l : Fin (RS.width (degree j.s (Ribbon.receiver305 g).degree)))
    (date : t ∈ Set.Ico e.u s.summit)
    (late : heightAt j e.y (posAt j.s (Ribbon.receiver305 g).degree p l) t+1 < j.s.process) :
    Serving.plane j e.y t (posAt j.s (Ribbon.receiver305 g).degree p l) (Slot.box Slot.util (laneAt j.s p)) =
      Ribbon.canonical (Ribbon.receiver305 g).scale z p l := by
  let A := Ribbon.receiver305 g
  have c := protect.column cap p away l
  let lane := laneAt j.s p
  let i := posAt j.s A.degree p l
  have base : Serving.plane j e.y e.u i (Slot.box Slot.util lane) = Ribbon.canonical A.scale z p l := by
    have h := congrFun (code p away) l
    rw [digit] at h
    exact (Caller.link A.frame j.n (block j.s j.L j.h e.y e.u) i c.on _).symm.trans h
  have one := protect.firstRewrite cap code.conforms
  have two := protect.secondRewrite cap one
  rw [code.rebuilt clean] at one two
  have small := railLow (by decide : Slot.util < 30) lane
  rcases lt_or_ge (heightAt j e.y i t) (enter j.s) with cold|hot
  · refine Eq.trans (arrivalBit lane date.1 c.on (c.run.1.during le_rfl date.1 date.2.le) ?_) base
    intro w atW
    have dw : w ∈ Set.Ico e.u s.summit := ⟨atW.1,atW.2.trans date.2⟩
    exact ⟨lt_of_not_ge fun h => cold.not_ge (h.trans (c.mono dw h atW.2.le date.2.le)),c.position dw⟩
  rcases lt_or_ge (heightAt j e.y i t) (leave j.s 5) with mid|done
  · let L := (localVisit j.s 0).legalPeriod
    have five : leave j.s 5 = enter j.s+6*L := by
      simp only [leave,cycleAt,show (5 : Fin 6).val = 5 from rfl]
      omega
    have posL : 0 < L := by
      by_contra! h
      rw [Nat.le_zero.mp h] at five
      omega
    let n := (heightAt j e.y i t-enter j.s)/L
    have n6 : n < 6 := by rw [Nat.div_lt_iff_lt_mul posL]; omega
    let h : Fin 6 := ⟨n,n6⟩
    have lo : cycleAt j.s h ≤ heightAt j e.y i t := by
      have := Nat.div_mul_le_self (heightAt j e.y i t-enter j.s) L
      change enter j.s+n*L ≤ _
      change n*L ≤ _ at this
      omega
    have hi : heightAt j e.y i t < leave j.s h := by
      have a := Nat.lt_div_mul_add (a:=heightAt j e.y i t-enter j.s) posL
      change _ < enter j.s+n*L+L
      change _ < n*L+L at a
      omega
    obtain ⟨u₀,b₀⟩ := c.crossing date (Nat.le_add_right _ _) lo
    have start : Serving.plane j e.y u₀ i (Slot.box Slot.util lane) = Ribbon.canonical A.scale z p l :=
      protect.cycles cap code clean h p away l u₀ b₀
    have ut := b₀.before c (Nat.le_add_right _ _) date lo
    by_cases plain : Slot.util = bank h → heightAt j e.y i t < Legal.ballot j.s h
    · refine (c.stay b₀ ut date.2 (Nat.le_add_right _ _) late small fun m a b => ?_).trans start
      refine spared_op h c.on lane a (b.trans_lt hi) (by decide) (by decide) (fun eq => b.trans_lt (plain eq)) ?_
      intro w eq
      unfold Slot.util Slot.check at eq
      omega
    push Not at plain
    obtain ⟨eq,due⟩ := plain
    have cb : cycleAt j.s h ≤ Legal.ballot j.s h := Nat.le_add_right _ _
    have hot' : enter j.s ≤ Legal.ballot j.s h := (Nat.le_add_right _ _).trans cb
    obtain ⟨u₁,b₁⟩ := c.crossing date hot' due
    have start₁ : Serving.plane j e.y u₁ i (Slot.box Slot.util lane) = Ribbon.canonical A.scale z p l := by
      refine (c.spare h lane b₀ b₁ cb le_rfl (spanEnd j.s h ▸ Nat.le_add_right _ _) (by decide) (by decide)
        (fun _ => le_rfl) ?_).trans start
      intro w eq
      unfold Slot.util Slot.check at eq
      omega
    have reads : TruthAt e s h := by
      intro k a
      rw [← eq]
      have same : Spells g j scar z (Serving.snap j e.y a.c (readAge j.s h k)) :=
        fun p off => (protect.cycles cap code clean h).read protect cap a p off
      exact (same.read clean).trans (code.read clean).symm
    refine c.stepped (fun t => Serving.plane j e.y t i (Slot.box Slot.util lane) = Ribbon.canonical A.scale z p l)
      (b₁.before c hot' date due) b₁.date.1 date.2 start₁
      (fun a b eq h => (congrArg (Caller.Field.pin A j (Slot.box Slot.util lane)) eq).symm.trans h) ?_
    intro w q v uq qv vt act held old
    have dq : q ∈ Set.Ico e.u s.summit := ⟨b₁.date.1.trans uq,(qv.trans_le vt).trans date.2⟩
    have hq : Legal.ballot j.s h ≤ heightAt j e.y i q :=
      b₁.age.ge.trans (c.mono b₁.date (hot'.trans_eq b₁.age.symm) uq dq.2.le)
    have top := c.mono dq (hot'.trans hq) (qv.le.trans vt) date.2.le
    have vote := (c.call dq.1 qv (vt.trans_lt date.2) act held (hot'.trans hq) (by omega)).2 h hq (top.trans_lt hi) lane
    rw [← eq] at vote
    refine vote.trans ((protect.checked cap eq.symm reads p away l dq hq (top.trans_lt hi)).trans ?_)
    rw [code.rebuilt clean]
  have le : enter j.s ≤ leave j.s 5 := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  obtain ⟨u₂,b₂⟩ := c.crossing date le done
  have hold := b₂.before c le date done
  have eq : leave j.s 5 = Warp.ready (localVisit j.s 0) := by
    simp only [leave,cycleAt,enter,Warp.ready,show (5 : Fin 6).val = 5 from rfl]
    change j.s.compute + Eval.unit j.s + 5*(localVisit j.s 0).legalPeriod +
      (localVisit j.s 0).legalPeriod = j.s.compute + (Eval.unit j.s + 6*(localVisit j.s 0).legalPeriod)
    omega
  refine Eq.trans (retained 1 lane hold c.on (c.run.1.during b₂.date.1 hold date.2.le) ?_) (two p away l u₂ b₂)
  intro w atW
  have dw : w ∈ Set.Ico e.u s.summit := ⟨b₂.date.1.trans atW.1,atW.2.trans_lt date.2⟩
  have bottom := c.mono b₂.date (le.trans_eq b₂.age.symm) atW.1 dw.2.le
  have hw : leave j.s 5 ≤ heightAt j e.y i w := b₂.age.ge.trans bottom
  have top := c.mono dw (le.trans hw) atW.2 date.2.le
  exact ⟨eq ▸ hw,by omega,c.position dw⟩

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any.Shield.stands
