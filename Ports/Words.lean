module

public import Ports.Latch
public import Wait.Alike
public import Gacs.Paper.Frontier.DuetReadScar
public import Gacs.Paper.Frontier.ReceiptPreserveRead

/-! CLAUDE_1, 23 December 2026. §§19.4–6, 20.2. The two rewrites of a side bank read what the closed latches held,
outside one mask of two bursts, and restore the full word. So every undamaged pass reads that word on that side,
wherever the strike falls after the latches have closed. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
open Legal Live.Parity
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow}
    {r k : Fin 3} {i l : ℕ} {t v u : Time} {s : Six.Schedule e} {scar : Fin 2 → ℕ} {d lane : Bool}

/-- The columns of the symbols outside one mask survive. -/
def Columns (e : j.RecoveryWindow) (s : Six.Schedule e) (scar : Fin 2 → ℕ) : Prop :=
  ∀ p : Fin (checks j.s+8), Twenty.outside scar p.val →
    ∀ k : Fin (RS.width (degree j.s (Ribbon.receiver305 g).degree)),
      Column e s (posAt j.s (Ribbon.receiver305 g).degree p k)

theorem Shield.columns (protect : Shield e s scar) (cap : captures j.r j.h e.y e.u) : Columns e s scar :=
  fun p away k => protect.column cap p away k

/-- What the closed latches of one side held, on the columns outside the mask. -/
def Taped (e : j.RecoveryWindow) (s : Six.Schedule e) (scar : Fin 2 → ℕ) (d : Bool) (ink : Ribbon.Ink) : Prop :=
  ∀ p : Fin (checks j.s+8), Twenty.outside scar p.val →
    ∀ k : Fin (RS.width (degree j.s (Ribbon.receiver305 g).degree)),
      let i := posAt j.s (Ribbon.receiver305 g).degree p k
      ∃ v, Closed e s i v ∧
        Post.digit j e.y i v d (laneAt j.s p) = ink i (Slot.box Slot.util (laneAt j.s p))

/-- One rail on the columns outside the mask, at the first call of one age. -/
def RailAt (e : j.RecoveryWindow) (s : Six.Schedule e) (scar : Fin 2 → ℕ) (l a : ℕ) (w : Slate j) : Prop :=
  ∀ p : Fin (checks j.s+8), Twenty.outside scar p.val →
    ∀ k : Fin (RS.width (degree j.s (Ribbon.receiver305 g).degree)),
    let i := posAt j.s (Ribbon.receiver305 g).degree p k
    ∀ t, Beat e s i a t → Serving.plane j e.y t i (Slot.box l (laneAt j.s p)) = w p k

def cyc (s : Level) (n : ℕ) := enter s + n*(localVisit s 0).legalPeriod

theorem cyc_leave (s : Level) (h : Fin 6) : leave s h = cyc s (h.val+1) := by
  rw [leave,cycleAt,cyc,Nat.succ_mul,Nat.add_assoc]

theorem cyc_mono (s : Level) {a b : ℕ} (ab : a ≤ b) : cyc s a ≤ cyc s b :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ ab) _

/-- A rail is left alone by the rewrites of the other banks. -/
theorem Column.skip (c : Column e s i) (lane : Bool) (small : l ≤ 3) {a b : ℕ} (ab : a ≤ b)
    (top : b ≤ 6) (other : ∀ h : Fin 6, a ≤ h.val → h.val < b → l ≠ bank h)
    (x : Beat e s i (cyc j.s a) u) (y : Beat e s i (cyc j.s b) v) :
    Serving.plane j e.y v i (Slot.box l lane) = Serving.plane j e.y u i (Slot.box l lane) := by
  have low (n : ℕ) : enter j.s ≤ cyc j.s n := Nat.le_add_right _ _
  induction b, ab using Nat.le_induction generalizing v with
  | base =>
    have xy := x.before c (low a) y.date y.age.ge
    have yx := y.before c (low a) x.date x.age.ge
    rw [le_antisymm xy yx]
  | succ n an ih =>
    let h : Fin 6 := ⟨n,by omega⟩
    have edge : leave j.s h = cyc j.s (n+1) := cyc_leave j.s h
    have order : cycleAt j.s h ≤ leave j.s h := Nat.le_add_right _ _
    rw [← edge] at y
    obtain ⟨w,z⟩ := c.crossing y.date (d:=cycleAt j.s h) (low n) (order.trans_eq y.age.symm)
    refine (c.spare h lane z y order le_rfl le_rfl (by omega) (by unfold Slot.decoded;omega)
      (fun eq => (other h an (Nat.lt_succ_self n) eq).elim) ?_).trans
      (ih (by omega) (fun h a b => other h a (b.trans (Nat.lt_succ_self n))) z)
    intro q bad
    unfold Slot.check at bad
    omega

theorem Column.toRead {h : Fin 6} (c : Column e s i) (lane : Bool) (small : l ≤ 3)
    (start : Beat e s i (cycleAt j.s h) u) (stop : Beat e s i (readAge j.s h k) v) :
    Serving.plane j e.y v i (Slot.box l lane) = Serving.plane j e.y u i (Slot.box l lane) := by
  have room : 400000000 ≤ j.s.plan.R :=
    (show 400000000 ≤ 2*SelfOrg.cost by decide).trans (Assembly.receiver.large g)
  have bound : readAge j.s h k ≤ Legal.ballot j.s h := by
    have p := between (Ribbon.receiver305 g) j h k
    have later : writeAge j.s h k ≤ Legal.stored j.s h k := by
      unfold Legal.stored pulseStart Pulse.endAge;omega
    exact le_trans (p.2.1.trans p.2.2.1)
      (later.trans (storedBy (Ribbon.receiver305 g) j h k).2)
  refine c.spare h lane start stop (by simp only [readAge,startRead];omega) le_rfl
    (bound.trans (endBounds j.s h room).2.1.le) (by omega) (by unfold Slot.decoded;omega) (fun _ => bound) ?_
  intro q bad
  unfold Slot.check at bad
  omega

theorem RailAt.read {w : Slate j} {h : Fin 6} (fixed : RailAt e s scar l (cycleAt j.s h) w) (small : l ≤ 3)
    (cols : Columns e s scar) (a : Round e s h k) :
    ∀ p : Fin (checks j.s+8), Twenty.outside scar p.val →
    Ribbon.wordAt (checks j.s) (degree j.s (Ribbon.receiver305 g).degree) l
      (Serving.snap j e.y a.c (readAge j.s h k)) p = w p := by
  intro p away
  funext q
  have c := cols p away q
  obtain ⟨t,beat⟩ := c.staging a
  let lane := laneAt j.s p
  have own : Pulse.own (Slot.box l lane) := Or.inl (railLow (by omega : l < 30) lane)
  rw [digit,Serving.snap,ite_eq_left own]
  exact (c.toRead lane small beat (a.beats c.on).1).trans (fixed p away q t beat)

/-- If every undamaged check of one rewrite reads one word, the rewrite leaves that word outside the mask. -/
theorem promoted {h : Fin 6} (cols : Columns e s scar) (own : bank h = l) {z : Upper.Raw j.s (Ribbon.Solo j.s)}
    (reads : ∀ k : Fin 3, ∀ a : Round e s h k,
      Ribbon.readBand ((Ribbon.receiver305 g).headerWidth j.n) (bank h)
        (Serving.snap j e.y a.c (readAge j.s h k)) = z) :
    RailAt e s scar l (leave j.s h) (Ribbon.canonical (Ribbon.receiver305 g).scale z) := by
  intro p away q i t beat
  have c := cols p away q
  let lane := laneAt j.s p
  have stamp := c.stamp lane beat
  rw [own] at stamp
  refine stamp.trans ?_
  obtain ⟨skip,good⟩ := twoChecks g s h
  refine Ribbon.voted
    (fun k => Serving.plane j e.y t i (Slot.box (Slot.check k.val) lane)) _ skip ?_
  intro k ok
  obtain ⟨a⟩ := good k ok
  have vote := single g e.y h k a.deck a.dates
  dsimp only at vote
  rw [reads k a] at vote
  have row := congrFun (congrFun vote p) q
  have small : Slot.check k.val < 30 := by unfold Slot.check;omega
  have own : Pulse.own (Slot.box (Slot.check k.val) lane) := Or.inl (railLow small lane)
  rw [digit,Serving.snap,ite_eq_left own] at row
  exact (c.store lane (a.beats c.on).2 beat).trans row

/-- The comparison of `readScar`, with the first word on any rail. -/
theorem readRail {s : Level} {r : ℕ} (ok : Scale s.plan r) (room : Ribbon.Room s r)
    {x y : Ribbon.Ink} {scar : Fin 2 → ℕ} (source : conforms ok scar y)
    (same : ∀ p : Fin (checks s + 8), Twenty.outside scar p.val →
      Ribbon.wordAt (checks s) (degree s r) l x p =
      Ribbon.wordAt (checks s) (degree s r) Slot.util y p) :
    Ribbon.readBand room l x = Ribbon.readBand room Slot.util y := by
  let x' : Ribbon.Ink := fun i k => x i (k - 2*Slot.util + 2*l)
  have eq : Ribbon.wordAt (checks s) (degree s r) Slot.util x' =
      Ribbon.wordAt (checks s) (degree s r) l x := by
    funext p k
    rw [digit,digit]
    change x _ (Slot.box Slot.util (laneAt s p) - 2*Slot.util + 2*l) = x _ (Slot.box l (laneAt s p))
    congr 1
    unfold Slot.box
    omega
  exact (Ribbon.shifted room eq).symm.trans
    (readScar ok room source (fun p away => (congrFun eq p).trans (same p away)))

def firstOf (d : Bool) : Fin 6 := if d then 2 else 0
def nextOf (d : Bool) : Fin 6 := if d then 3 else 1

theorem bank_first (d : Bool) : bank (firstOf d) = Slot.retrieved d := by cases d <;> decide
theorem bank_next (d : Bool) : bank (nextOf d) = Slot.retrieved d := by cases d <;> decide
theorem small_side (d : Bool) : Slot.retrieved d ≤ 3 := by cases d <;> decide

theorem Taped.start {ink : Ribbon.Ink} (tape : Taped e s scar d ink) (cols : Columns e s scar) :
    RailAt e s scar (Slot.retrieved d) (cycleAt j.s (firstOf d))
      (Ribbon.wordAt (checks j.s) (degree j.s (Ribbon.receiver305 g).degree) Slot.util ink) := by
  intro p away q i t beat
  have c := cols p away q
  obtain ⟨v,closed,bit⟩ := tape p away q
  have zero : cyc j.s 0 = enter j.s := by unfold cyc;omega
  obtain ⟨u,first⟩ := c.crossing beat.date (d:=cyc j.s 0) (Nat.le_add_right _ _)
    ((cyc_mono j.s (Nat.zero_le (firstOf d).val)).trans_eq beat.age.symm)
  have pass := c.skip (laneAt j.s p) (small_side d) (a:=0) (b:=(firstOf d).val) (Nat.zero_le _)
    (firstOf d).isLt.le (by
      intro h _ lt
      revert h
      cases d <;> decide) first beat
  rw [zero] at first
  rw [digit]
  exact pass.trans ((c.opening closed first d _).trans bit)

/-- **After its two rewrites the side bank carries the full word outside the mask.** -/
theorem Taped.restored {ink : Ribbon.Ink} (tape : Taped e s scar d ink) (cols : Columns e s scar)
    (source : conforms (s:=j.s) (Ribbon.receiver305 g).scale scar ink) :
    RailAt e s scar (Slot.retrieved d) (leave j.s (nextOf d))
      (Ribbon.canonical (Ribbon.receiver305 g).scale
        (Ribbon.readBand ((Ribbon.receiver305 g).headerWidth j.n) Slot.util ink)) := by
  let A := Ribbon.receiver305 g
  have one : RailAt e s scar (Slot.retrieved d) (leave j.s (firstOf d))
      (Ribbon.canonical A.scale (Ribbon.readBand (A.headerWidth j.n) Slot.util ink)) := by
    refine promoted cols (bank_first d) (fun k a => ?_)
    rw [bank_first]
    exact readRail A.scale (A.headerWidth j.n) source ((tape.start cols).read (small_side d) cols a)
  have edge : leave j.s (firstOf d) = cycleAt j.s (nextOf d) := by
    rw [cyc_leave]
    cases d <;> rfl
  rw [edge] at one
  refine promoted cols (bank_next d) (fun k a => ?_)
  rw [bank_next]
  have same := one.read (small_side d) cols a
  refine (Ribbon.idempotent (s:=j.s) A.scale (A.headerWidth j.n) _ (x:=ink) (l':=Slot.util) ?_).1
  refine burst_apart (β:=2) (t:=2) ⟨scar,?_⟩
  intro p ne
  by_contra miss
  exact ne (same p (fun n q => miss ⟨n,q⟩))

/-- Every argument rail of a pass holds what it held at the end of the rewrites. -/
theorem Column.served (c : Column e s i) (p : Record e r) (ok : fitsSix e s r p) (y : Fin 3) (lane : Bool) :
    ∃ t, Beat e s i (leave j.s 5) t ∧
      Serving.snap j e.y p.dates (jobBegin j.s r y) i (Slot.box (sourceRail y) lane) =
      Serving.plane j e.y t i (Slot.box (sourceRail y) lane) := by
  have eq : leave j.s 5 = Warp.ready (localVisit j.s 0) := by
    simp only [leave,cycleAt,enter,Warp.ready,show (5 : Fin 6).val = 5 from rfl]
    change j.s.compute + Eval.unit j.s + 5*(localVisit j.s 0).legalPeriod +
      (localVisit j.s 0).legalPeriod = j.s.compute + (Eval.unit j.s + 6*(localVisit j.s 0).legalPeriod)
    omega
  rw [eq]
  obtain ⟨date,_,ready,last⟩ := reading p y c.on
  have latest := ok.2.2.1.trans_lt (s.compute r).right.hi
  have start := p.within.1.trans date.1
  have finish := date.2.trans_lt latest
  have le : enter j.s ≤ Warp.ready (localVisit j.s 0) := by
    rw [← eq]
    exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  obtain ⟨t,beat⟩ := c.crossing ⟨start,finish⟩ le ready
  have hold := beat.before c le ⟨start,finish⟩ ready
  have inside : Pulse.own (Slot.box (sourceRail y) lane) := Or.inl (railLow (sourceFit y) lane)
  refine ⟨t,beat,?_⟩
  rw [Serving.snap,ite_eq_left inside]
  refine retained y lane hold c.on (c.run.1.during beat.date.1 hold finish.le) ?_
  intro w atW
  have current : w ∈ Set.Ico e.u s.summit :=
    ⟨beat.date.1.trans atW.1,atW.2.trans_lt finish⟩
  have bottom := c.mono beat.date (le.trans_eq beat.age.symm) atW.1 current.2.le
  have hot := beat.age.ge.trans bottom
  have top := c.mono current (le.trans hot) atW.2 finish.le
  exact ⟨hot,lt_of_le_of_lt (Nat.add_le_add_right top _) last,c.position current⟩

/-- **Every undamaged pass reads on this side the word that the closed latches held.** -/
theorem Taped.seen {ink : Ribbon.Ink} (tape : Taped e s scar d ink) (cols : Columns e s scar)
    (source : conforms (s:=j.s) (Ribbon.receiver305 g).scale scar ink)
    (p : Record e r) (ok : fitsSix e s r p) :
    p.vote.seen d = Ribbon.readBand ((Ribbon.receiver305 g).headerWidth j.n) Slot.util ink := by
  let A := Ribbon.receiver305 g
  let y : Fin 3 := if d then 2 else 0
  have rail : sourceRail y = Slot.retrieved d := by cases d <;> rfl
  have view : p.vote.seen d = p.before y := by cases d <;> rfl
  rw [view]
  unfold Record.before
  refine (Ribbon.idempotent (s:=j.s) A.scale (A.headerWidth j.n) _ (x:=ink) (l':=Slot.util) ?_).1
  refine burst_apart (β:=2) (t:=2) ⟨scar,?_⟩
  intro z ne
  by_contra miss
  have away : Twenty.outside scar z.val := fun n q => miss ⟨n,q⟩
  refine ne ?_
  funext k
  have c := cols z away k
  obtain ⟨t,b,read⟩ := c.served p ok y (laneAt j.s z)
  have edge : cyc j.s ((nextOf d).val+1) ≤ leave j.s 5 := by
    rw [cyc_leave]
    exact cyc_mono j.s (Nat.succ_le_succ (Nat.le_of_lt_succ (nextOf d).isLt))
  obtain ⟨u,first⟩ := c.crossing b.date (d:=cyc j.s ((nextOf d).val+1)) (Nat.le_add_right _ _)
    (edge.trans_eq b.age.symm)
  have six : leave j.s 5 = cyc j.s 6 := cyc_leave j.s 5
  rw [six] at b
  have pass := c.skip (laneAt j.s z) (small_side d) (a:=(nextOf d).val+1) (b:=6)
    (nextOf d).isLt le_rfl (by
      intro h low _
      revert h
      cases d <;> decide) first b
  have word := tape.restored cols source z away k u (by rw [cyc_leave];exact first)
  rw [digit]
  refine read.trans ?_
  rw [rail]
  exact pass.trans word

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any.Taped.seen
