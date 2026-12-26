module

public import Gacs.Paper.Uniform.LiveCold23
public import Gacs.Paper.Uniform.LiveLane23
public import Gacs.Paper.Uniform.LiveEntryCompute
public import Gacs.Paper.Uniform.LiveParityReads

/-! §19.5. Extract every actual pre-Process broad call. At
closing, the old vote overwrites only the Hold lane. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.Recover
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Repair
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z : ℕ}

private theorem displayed (o : Orders) (f : Bool → Bool) (a : ∀ j, f j = true) :
    visible o f = o := by
  have unit (r : Ref) : absent f r = false := by unfold absent; cases r.1 <;> simp [a]
  have direct (b : Act) : screen f b = b := by
    cases b <;> simp [screen,copyShown,andShown,unit]
  have l : (fun i => (o.move i).filter (fun q => f q.1)) = o.move := by
    funext i
    cases e : o.move i <;> simp [a]
  have r : (fun i => if (o.move i).any (fun q => !f q.1) then Act.fill false
      else screen f (o.action i)) = o.action := by
    funext i
    cases e : o.move i <;> simp [a,direct]
  exact congrArg₂ (fun g h => Orders.mk o.put o.get g h) l r


theorem holdAway (s : Level) (n : ℕ) (o w : Orders) (k : ℕ) (e : watches k) :
    let l := Live.merge (hold s n o) w
    l.put = o.put ∧ Mail.code l k false = Mail.code (Live.merge o w) k false := by
  unfold hold
  split
  · have z := elsewhere e
    simp only [Mail.code,Live.merge,Orders.majority,Orders.act,Mail.equality,z,
      ite_false,and_false,and_true,Bool.false_eq_true]
  exact ⟨rfl,rfl⟩

def first (s : Level) (p : Plan) (i : ℤ) (t : ℕ) :=
  (Visit.mk s i p.setup).compute (clock s (Wave.count s i t))

variable {root : Turn.seat s.next x = 0} {y : Wave.Triple s}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (cd : Writing p s)
    (room : Slot.boxes ≤ mailCount s)
    (r : Wave.inside s.next i)
    (lo : s.next.compute ≤ Wave.count s.next i t)
    (hi : t < date s.next i s.next.process)


include h r lo hi in
theorem timed : Turn.rowAt d.paint (Turn.Powered.controls (d.line v t)) t := by
  have f := sides _ _ r
  have e : s.next.Q ≤ s.next.compute := Fabric.available _
  have g := stages s.next
  unfold date at hi
  exact (h.sound t (by omega) (Wave.warm lo)).clock

include h root r lo hi md cd in
set_option maxHeartbeats 950000 in
theorem action {a : Act} (ord : p.codec = wires ∨ Parity.Warp.ordinary (first s.next p i t))
    (w : watches k)
    (act : readsAs (first s.next p i t) k a) :
    let o := (p.call (d.site v x t i).blur).effect.orders
    o.put = none ∧ Mail.code o k false = (none,a) := by
  let z := (d.site v x t i).blur
  let q := first s.next p i t
  let n := Wave.count s.next i t
  have c := timed h r lo hi
  have endAt : n < s.next.process := by
    unfold n Wave.count; unfold date at hi; have := stages s.next;omega
  obtain ⟨atSite,age⟩ := Seed.located c root r
  have now : (current z).head.age = n :=
    age.trans (Nat.mod_eq_of_lt (by have := stages s.next; omega))
  have addr : (current z).head.addr = i := atSite
  have live : (current z).head.member = true := by
    change decide ((d.site v x t i).data.center.2.1.kind = .member) = true
    rw [Seed.member c];rfl
  have cut : Access.cut z = false := by
    rw [Access.cut,decide_eq_false_iff_not]
    intro e
    have j : (current z).head.age = s.next.U-1 := e.1.1
    rw [now] at j
    have := stages s.next
    omega
  have g : Access.job p z = q := by
    rw [Access.job,Visit.issue,Access.visit,now,addr,ite_eq_right
      (by exact fun (e : s.next.process ≤ n ∧ _) => endAt.not_ge e.1),ite_eq_left live]
    rfl
  have closed : Access.initialOps p.mode z = Gacs.Paper.Uniform.Live.Deck23.lanesOf s.next (d.port v x t i) {} := by
    rw [md]; exact Access.initial_late (by rw [now]; exact lo)
  let o := Gacs.Paper.Uniform.Live.Deck23.lanesOf s.next (d.port v x t i) {}
  let wide := ((q.pending.map p.codec).getD {}).wide
  have band : Access.endingOps p z = hold s.next n (q.assign o) := by
    have lg : q.leg = none := act.1
    simp only [Access.endingOps,Access.carry,Access.selected,Access.assigned,g,cut,closed,
      live,now,lg,carrying_none,Bool.false_and,Bool.false_eq_true,↓reduceIte]
    rfl
  have row : Access.wideOps p z = wide := by
    rw [Access.wideOps,Access.codecRows,Access.pending,g]
  have f : ∀ j, Access.sees z j = true := by
    intro j
    change ((d.oldInput v x t i).side j).head.live = true
    rw [peerHead c]
    change decide ((d.site v x t (i+sign j)).data.center.2.1.kind.live) = true
    rw [Seed.member c]
    decide
  have start := Gacs.Paper.Uniform.Live.Deck23.mailOnly s.next (d.port v x t i)
  have go := act.2 o start.1 start.2 (Gacs.Paper.Uniform.Live.Deck23.spared _ _ k false (by have:=size w;omega))
  have e := holdAway s.next n (q.assign o) wide k w
  dsimp only
  change (p.call z).effect.orders.put = none ∧ Mail.code (p.call z).effect.orders k false = _
  rw [Access.orders,displayed _ _ f,band,row]
  refine ⟨e.1.trans go.1,e.2.trans (Eq.trans ?_ go.2)⟩
  change Mail.code (Live.merge (q.assign o) wide) k false =
    Mail.code (Live.merge (q.assign o) ((q.pending.map wires).getD {}).wide) k false
  rcases ord with same|call
  · unfold wide; rw [same]
  rcases cd with same|⟨prog,_,r₀,ok⟩
  · unfold wide;rw [same]
  have l := Parity.Warp.projectedOrder (v:=visitAt p s i)
      (c:=clock s.next n) prog call r ok w.2
  exact Prod.ext (Parity.Warp.merged l.1 _).1 (Parity.Warp.merged l.1 _).2


end
end Gacs.Paper.Uniform.Live.Systematic.Recover
