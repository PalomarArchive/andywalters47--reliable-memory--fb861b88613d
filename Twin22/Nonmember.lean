module

public import Twin22.Pin

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 1200000
variable {s : Level} {P : Tower} {n i k : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}
variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
    {δ : ℝ} {j : Stage a.design δ}
variable {x o : ℤ} {q t : Time} {d : Bool}
open Splice
variable {b : Bool} {u v₀ w : Time} {r : ℕ}
open Ribbon RS
variable {l : Fin 3} {z : ℕ}
open Gap15 Seventeen.Locus
variable {h : Time}

variable {p₀ : ℕ}


namespace Twin
open Live.Desk.Wave.LocalCopy

/-- A courier deposit at any other bank or stack cannot write the
narrow Hold coordinates, including on the physical floor. -/
theorem carry {o : Orders} {l : Leg}
    (h₀ : quietPort o (.bank (Slot.box Slot.hold d)))
    (off : Place.bank (Slot.box Slot.hold d) ≠ l.route.dst.place) (s : Level)
    (u : Ten.Input Courier) :
    quietPort (l.route.remember (l.step s u o).2) (.bank (Slot.box Slot.hold d)) := by
  have a : Allocated s (.bank (Slot.box Slot.hold d)) := by change Slot.box Slot.hold d < 60;cases d <;> decide
  apply quietPort.act _ (quietPort.inner a _).2
  unfold Leg.step
  dsimp only
  split_ifs
  · exact h₀
  · exact h₀.act (quietPort.inner a _).1 _
  · unfold Copy.aligned
    split
    · exact h₀
    split
    next _ _ _ e => rw [e] at off; exact h₀.take off _
    next _ _ _ e => rw [e] at off; exact h₀.into off _
    · exact h₀
    exact h₀
  have save : ∀ (m : Mutation) (v : Bool),
      quietPort (l.route.dispatch m v o) (.bank (Slot.box Slot.hold d)) :=
    fun m v => h₀.dispatch a l.route m v
  unfold Copy.receive
  split
  · exact save _ _
  split
  · exact save _ _
  split
  · exact save _ _
  next j e =>
    rw [e] at off
    exact (save _ _).take off _

def offAddress (d : Bool) (leg : Option Leg) :=
  ∀ l, leg = some l → Place.bank (Slot.box Slot.hold d) ≠ l.route.dst.place

theorem clearRun (s : Level) (c : Copy) (t : ℕ)
    (off : Place.bank (Slot.box Slot.hold d) ≠ c.dst.place) :
    offAddress d (c.run s t) := by
  intro l same
  unfold Copy.run Copy.route at same
  have buff : Place.bank (Slot.box Slot.hold d) ≠ .bank (Slot.box Slot.buffer false) := by
    simp only [ne_eq,Place.bank.injEq]
    cases d <;> decide
  split_ifs at same <;> simp only [Option.map_some,Option.map_none,Option.some.injEq] at same
    <;> first | contradiction | (subst l;exact off) | (subst l;exact buff)

theorem spreadSafe (s : Level) (p t : ℕ) :
    offAddress d (Live.spread s p Slot.decoded 0 t false true) ∧
    offAddress d (Live.spread s p Slot.updated 0 t true) := by
  constructor <;> simp only [Live.spread, Bool.false_eq_true,ite_true,ite_false] <;> split
  · exact fun _ h => by contradiction
  · apply clearRun
    unfold unload
    split <;> dsimp only [Live.lane,Live.low,Live.high] <;> simp only [ne_eq,Place.bank.injEq] <;> cases d <;> decide
  · exact fun _ h => by contradiction
  apply clearRun
  unfold unload
  split
  · exact fun g => by contradiction
  simp only [Copy.reverse,Live.lane,ne_eq,Place.bank.injEq]
  cases d <;> cases (t / (20 * s.Q) != 1) <;> decide

def ReserveGoal : Prop :=
  ∀ {s : Level} (cfg : Live.Config) (y : Ten.Input View) (cross adv : Bool), cfg.mode = .guarded →
    let vis : Visit := ⟨s,y.center.head.addr,cfg.setup⟩
    y.center.head.member = false → Rain.due vis y.center.head = false →
    (y.center.head.germ = true → innerAddr s y.center.head.addr →
      s.process ≤ y.center.head.age → ¬ finalCall vis (y.center.head.age-s.process)) →
    ∀ d, (issueWith Emergence.program s cfg y cross adv).mail.narrow (Slot.box Slot.hold d) =
      y.center.old.narrow (Slot.box Slot.hold d)

def separate (d : Bool) (u : Live.Task) : Prop :=
  offAddress d u.leg ∧ u.assign = id ∧
    (u.pending.map (fun z => scalarJob z (Emergence.program z).narrow)).getD {} = {}

theorem idle (d : Bool) : separate d Live.blank :=
  ⟨fun _ h => by contradiction,rfl,rfl⟩

theorem safeLift (v : Visit) (k : ℕ) (off : ¬finalCall v k) (d : Bool) :
    separate d (v.lift k) := by
  unfold Visit.lift
  dsimp only
  split
  · split
    · exact ⟨(spreadSafe (d:=d) v.s _ _).1,rfl,rfl⟩
    split
    · exact ⟨fun _ h => by contradiction,rfl,rfl⟩
    exact ⟨(spreadSafe (d:=d) v.s _ _).2,rfl,rfl⟩
  split
  next h =>
    have j := Bool.and_eq_true_iff.mp h
    exact False.elim (off ⟨beq_iff_eq.mp j.1,of_decide_eq_true j.2⟩)
  exact idle d

theorem safePort (s : Level) (y : Ten.Input View)  (adv : Bool)
    {leg : Option Leg} (free : offAddress d leg) :
    Systematic.quiet (carrying s y leg (Gacs.Paper.Uniform.Live.Deck23.stage s y) adv).2
      (Slot.box Slot.hold d) := by
  have old : Systematic.quiet (Gacs.Paper.Uniform.Live.Deck23.stage s y) (Slot.box Slot.hold d) :=
    Live.Caller.cleanHold s y d
  cases leg with
  | none => exact old
  | some u =>
    cases adv
    · exact old
    have h : quietPort (Gacs.Paper.Uniform.Live.Deck23.stage s y) (.bank (Slot.box Slot.hold d)) :=
      ⟨by simp [(Gacs.Paper.Uniform.Live.Deck23.stage_only s y).1],Prod.ext old.1 old.2⟩
    exact Prod.mk.inj (carry h (free u rfl) s (wavePorts y u.route.travel)).2

theorem reserve : ReserveGoal := by
  intro s cfg y cross adv mode vis mem off forbid d
  let task := vis.issue cfg.upperUtility y.center.head y.center.old.votes.order
  have guarded : separate d task := by
    unfold task
    rw [Visit.issue]
    split
    next h =>
      rw [Visit.proc]
      split
      next e =>
        have e₀ := Bool.and_eq_true_iff.mp e
        rw [Rain.mark,ite_eq_right (by rw [off];decide)]
        exact safeLift vis _ (forbid e₀.1 (of_decide_eq_true e₀.2) h.1) d
      rw [mem]
      simp only [Bool.not_false,ite_true,Rain.mark,off,Bool.false_eq_true,ite_false]
      exact idle d
    rw [mem]
    exact idle d
  obtain ⟨free,fixed,plain⟩ := guarded
  have z : (task.pending.map
      (fun u => scalarJob u ((task.pending.map Emergence.program).getD {}).narrow)).getD {} =
      ({} : Orders) := by
    cases e : task.pending <;> rw [e] at plain <;> exact plain
  rw [Gacs.Paper.Uniform.Live.Deck23.issue_other _ _ _ _ _ _ _ _ (by cases d <;> decide)]
  dsimp only [rawIssue]
  simp only [Gacs.Paper.Uniform.Live.Protection.absent mem]
  change weave y (Live.visible (narrowRow _ _ task.pending) _) _ = _
  unfold task vis at fixed z free ⊢
  simp only [mem,Bool.and_false,Bool.false_eq_true,ite_false,fixed,id_eq,narrowRow,z]
  rw [mode]
  exact Live.Caller.keep y _ _ (by cases d <;> decide) (safePort s y adv free)

theorem finishing {x : Ten.Input View} (cfg : Live.Config) (cross adv : Bool) (mode : cfg.mode = .guarded) (mem : x.center.head.member = false)
    (other : Rain.due ⟨s,x.center.head.addr,cfg.setup⟩ x.center.head = false)
    (late : s.process + Start.LiftSlot.elapsed ⟨s,x.center.head.addr,cfg.setup⟩ ≤ x.center.head.age)
    (d : Bool) :
    (issueWith Emergence.program s cfg x cross adv).mail.narrow (Slot.box Slot.hold d) =
      x.center.old.narrow (Slot.box Slot.hold d) := by
  let q := (⟨s,x.center.head.addr,cfg.setup⟩ : Visit).issue cfg.upperUtility
    x.center.head x.center.old.votes.order
  obtain ⟨(empty : q.leg = none),(fixed : q.assign = id),free⟩ := Start.LiftSlot.inactive cfg mem other late
  have z : (q.pending.map
      (fun u => scalarJob u ((q.pending.map Emergence.program).getD {}).narrow)).getD {} =
      ({} : Orders) := by
    change (q.pending.map (fun u => scalarJob u (Emergence.program u).narrow)).getD {} = _ at free
    cases e : q.pending <;> rw [e] at free <;> exact free
  rw [Gacs.Paper.Uniform.Live.Deck23.issue_other _ _ _ _ _ _ _ _ (by cases d <;> decide)]
  dsimp only [rawIssue]
  simp only [Gacs.Paper.Uniform.Live.Protection.absent mem]
  change weave x (Live.visible (narrowRow _ _ q.pending) _) _ = _
  unfold q at empty fixed z ⊢
  simp only [mem,Bool.and_false,Bool.false_eq_true,ite_false,empty,fixed,carrying,id_eq,narrowRow,z]
  rw [mode]
  exact Live.Caller.keep x _ _ (by cases d <;> decide)
    (Live.Caller.cleanHold s x d)


open Stage WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
theorem nonmember {j : MachineStage g} (e : j.New) {a w q v : Time}
    (ed : Edition (g:=g) j e.x i a w e.v)
    (date : v ∈ Set.Ioc w e.v)
    (post : w ≤ q)
    (step : PhysicalRead j.A (pitch j e.x i) q v)
    (old : (j.data (pitch j e.x i) q).kind ≠ .vac)
    (mem : (j.data (pitch j e.x i) q).kind ≠ .member) (d : Bool) :
    (Caller.bank (Ribbon.receiver305 g).frame j.n (j.h (pitch j e.x i) v)).narrow (Slot.box Slot.hold d) =
    (Caller.bank (Ribbon.receiver305 g).frame j.n (j.h (pitch j e.x i) q)).narrow (Slot.box Slot.hold d) := by
  let x := pitch j e.x i
  let A := Ribbon.receiver305 g
  have safe := Impact.unexposed ed date step post
  have new : (j.data x v).kind ≠ .vac := by
    by_cases lat : (j.data x q).kind = .latent
    · exact fun bad => safe (.inl ⟨lat,bad⟩)
    exact (j.physical _ _ _ step.called).remains ⟨old,lat⟩
  let y := Caller.Field.portsAt A.frame j.n (Caller.Field.readAt A j x q)
  obtain ⟨aux,adv,cross,_,⟨faceOld,banked⟩,bits⟩ := exactPorts A step.called old new
  have head : y.center.head = Live.face (j.data x q) (Caller.bank A.frame j.n (j.h x q)).fresh := faceOld
  let cfg : Live.Config := ⟨.guarded,305,aux⟩
  have k : Slot.box Slot.hold d < Live.Ribbon.count := by cases d <;> decide
  refine (bits _ k).trans (Eq.trans ?_ (congrArg (fun u : Memory => u.narrow (Slot.box Slot.hold d)) banked))
  change (issueWith _ j.s cfg y cross adv).mail.narrow _ = y.center.old.narrow _
  have m : y.center.head.member = false := by rw [head];exact decide_eq_false mem
  have eq : y.center.head.age = posAge j x q := by rw [head];rfl
  let vis : Visit := ⟨j.s,y.center.head.addr,cfg.setup⟩
  have off : Rain.due vis y.center.head = false := by
    by_cases lat : (j.data x q).kind = .latent
    · have dead : y.center.head.live = false := by
        rw [head]
        change decide (j.data x q).kind.live = false
        rw [lat];decide
      simp [Rain.due,dead]
    have later := Impact.stillPaid ed (q:=q) ⟨post,step.before.le.trans date.2⟩ ⟨old,lat⟩ mem
    unfold Rain.due
    have silent : ¬(Rain.base vis.s ≤ y.center.head.age ∧
        y.center.head.age < Rain.base vis.s + 8000*vis.s.Q) := by
      rw [eq]
      exact fun h => h.2.not_ge (later h.1)
    rw [decide_eq_false silent,Bool.and_false]
  by_cases late : j.s.process + Start.LiftSlot.elapsed vis ≤ y.center.head.age
  · exact finishing (s:=j.s) (x:=y) cfg cross adv rfl m off late d
  refine reserve (s:=j.s) cfg y cross adv rfl m off ?_ d
  intro germ inner before active
  unfold vis at late
  rw [head] at late germ inner active before
  exact safe (.inr (.inr ⟨of_decide_eq_true germ,inner,before,lt_of_not_ge late,active⟩))

end Twin
end
end Gacs.Paper.Frontier.Cradle.Glass
