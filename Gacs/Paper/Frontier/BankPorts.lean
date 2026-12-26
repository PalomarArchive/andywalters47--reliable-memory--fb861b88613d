module

public import Gacs.Paper.Frontier.BankDates
public import Gacs.Paper.Frontier.CallerFullPort

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Banks
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity Stage Stage.Ballot
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 3800
set_option maxHeartbeats 1100000

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {lo hi t v q : Time}
    {i k pivot : ℕ} {r : Fin 3}

open scoped Control
open Loading.Serving Pulse
variable (b : Stretch j o lo hi pivot)

def cfg (s : Level) : Live.Config := ⟨.guarded,305,Access.utility s.next⟩

def readAt (x : ℤ) (t : Time) := Ten.neighborhood j.M.L j.M.B (atTime j.h t) x

def sampleAt (o : ℤ) (i : ℕ) (q : Time) :=
  Caller.Field.portsAt a.frame j.n (readAt a j (Nineteen.place j.s o i) q)

def operand (q : Ten.Input View) (a : Ref) :=
  if absent (fun j => (q.side j).head.live) a then false else lines (atSide q a.1) a.2

theorem ground (q : Ten.Input View) {r : Ref} (h : own r.2) (l : r.1 = none) :
    operand q r = q.center.old.narrow r.2 := by
  have y : Ribbon.stored r.2 = true := decide_eq_true (Or.inl (Pulse.bound h))
  simp [operand,absent,l,atSide,lines,feed,y]

theorem side (q : Ten.Input View) {r : Ref} (h : own r.2) {j : Bool} (l : r.1 = some j)
    (live : (q.side j).head.live = true) :
    operand q r = (q.side j).old.narrow r.2 := by
  have y : Ribbon.stored r.2 = true := decide_eq_true (Or.inl (Pulse.bound h))
  simp [operand,absent,l,atSide,lines,feed,y,live]

theorem pitch {t : Time} (band : members j.r j.h o t) (on : i < j.s.Q) :
    (j.cell (j.h (Nineteen.place j.s o i) t)).2.core.val.addr.val = i := by
  let h := (stateRow j.r j.h o t i).toHead
  have g : Twelve.legal h := (j.cell (j.h (Nineteen.place j.s o i) t)).2.core.property
  have r := (inner_iff 0 h).mp ((Twelve.placed 0 h g).1 (band.2.2 i on).2)
  have n : Twelve.index h = (i:ℤ) := band.1.2 i on
  exact (Int.emod_eq_of_lt r.1 r.2).symm.trans n

def insidePort (s : Level) (i : ℕ) (r : Ref) :=
  own r.2 ∧ (r.1 = some false → 0 < i) ∧ Pulse.cell i r < s.Q

def reads (o : ℤ) (i : ℕ) (t : Time) (z : Ten.Input View) :=
  ∀ r, insidePort j.s i r → Banks.operand z r = Parity.source (plane j o t) i r

variable (on : i < j.s.Q) (date : t ∈ Set.Icc lo hi)
include b on date

theorem contact (r : Ref) (ok : insidePort j.s i r) {side : Bool}
    (where' : r.1 = some side) :
    (readAt a j (Nineteen.place j.s o i) t).side side =
      j.h (point j o (Pulse.cell i r)) t := by
  let x := Nineteen.place j.s o i
  have eq : Gap15.near j.A x side = Nineteen.place j.s o (Pulse.cell i r) := by
    unfold Pulse.cell
    rw [where']
    cases side
    · have e := ok.2.1 where'
      cases i with
      | zero => omega
      | succ i => exact (j.pitch_next o i).2
    exact (j.pitch_next o i).1
  have row := b.strip.rows t date
  have live : member j.A (Gap15.near j.A x side) t := by rw [eq];exact (row.2.2 _ ok.2.2).2
  have m := j.raw_at (row.2.2 _ on).2 live (b.strip.safe i on _ date)
  rw [eq] at m
  exact m

theorem operands {z : Ten.Input View}
    (center : z.center.old = Caller.bank a.frame j.n (j.h (point j o i) t))
    (side : ∀ r, (j.cell ((readAt a j (Nineteen.place j.s o i) t).side r)).2.kind = .member →
      Caller.Field.seen (z.side r) (Caller.bank a.frame j.n ((readAt a j (Nineteen.place j.s o i) t).side r))) :
    reads a j o i t z := by
  intro r ok
  have m : Parity.source (plane j o t) i r = plane j o t (Pulse.cell i r) r.2 :=
    Pulse.addresses (x:=fun _ => plane j o t) (t:=0) r
  rw [m]
  rcases w : r.1 with _|l
  · rw [Banks.ground _ ok.1 w,center]
    simp only [Pulse.cell,w,plane]
    rfl
  · have e := contact a j b on date r ok w
    specialize side l
    rw [e] at side
    have h := side ((b.strip.rows t date).2.2 _ ok.2.2).2
    rw [Banks.side _ ok.1 w h.1,h.2]
    rfl



omit b on date in
theorem portsSeen (P : Tower) (n : ℕ) (arg : Ten.Input (P.floor n).S) (r : Bool)
    (alive : (P.cell n (arg.side r)).2.kind = .member) :
    Caller.Field.seen ((Caller.Field.portsAt P n arg).side r) (Caller.bank P n (arg.side r)) := by
  cases n with
  | zero => exact Caller.Field.bottomSide P arg r alive
  | succ n => exact Caller.Field.upperSide P arg r alive

structure ViewOf (o : ℤ) (i : ℕ) (q v : Time) (z : Ten.Input View) : Prop where
  member : z.center.head.member = true
  addr : z.center.head.addr = ↑i
  day : z.center.head.age = heightAt j o i q
  old : z.center.old = Caller.bank a.frame j.n (j.h (point j o i) q)
  localReads : reads a j o i q z
  next : i+1 < j.s.Q → (z.side true).head.live = true ∧
    (z.side true).bit = Caller.Field.terminal a.frame j.n (j.h (point j o (i+1)) q)
  out : ∃ adv, ∀ k < Live.Ribbon.count, plane j o v i k =
    (issueWith Live.Recover.Receiver.program j.s (cfg j.s) z false adv).mail.narrow k

omit date in
theorem observed (l : lo < q) (h : v ≤ hi)
    (call : PhysicalRead j.A (point j o i) q v) :
    ViewOf a j o i q v (sampleAt a j o i q) := by
  have tm : q ∈ Set.Icc lo hi := ⟨l.le,call.before.le.trans h⟩
  have live : (j.cell (j.h (point j o i) q)).2.kind = .member := ((b.strip.rows _ tm).2.2 _ on).2
  have kept : (j.cell (j.h (point j o i) v)).2.kind = .member :=
    ((b.strip.rows v ⟨l.le.trans call.before.le,h⟩).2.2 _ on).2
  obtain ⟨adv,⟨head,old⟩,back⟩ := Caller.Field.preciseStep (n:=j.n) a call.called
    (show (j.cell (j.h (point j o i) v)).2.kind.live by rw [kept];decide)
    (Ballot.notCut b.strip on b.time _ tm).ne
  let z := sampleAt a j o i q
  have hh : z.center.head = face (j.cell (j.h (point j o i) q)).2 z.center.old.fresh := by
    exact head.trans (by rw [show z.center.old = Caller.bank a.frame j.n (j.h (point j o i) q) from old]; rfl)
  refine ⟨?_,?_,?_,old,operands a j b on tm old (portsSeen a.frame j.n _),?_,adv,back⟩
  · rw [show (sampleAt a j o i q).center.head = _ from hh];exact decide_eq_true live
  · rw [show (sampleAt a j o i q).center.head = _ from hh];exact pitch a j (b.strip.rows _ tm) on
  · rw [show (sampleAt a j o i q).center.head = _ from hh];rfl
  intro pos
  have next : (readAt a j (Nineteen.place j.s o i) q).side true = j.h (point j o (i+1)) q :=
    contact a j b on tm (some true,0) ⟨Or.inl (by decide),by simp,pos⟩ rfl
  let x := readAt a j (Nineteen.place j.s o i) q
  have left : (a.frame.cell j.n (x.side true)).2.kind = .member := by
    change (j.cell ((readAt a j (Nineteen.place j.s o i) q).side true)).2.kind = _
    rw [next];exact ((b.strip.rows _ tm).2.2 _ pos).2
  obtain ⟨on',val⟩ := Caller.Field.port a.frame x left
  exact ⟨on',val.trans (congrArg (Caller.Field.terminal a.frame j.n) next)⟩

end
end Gacs.Paper.Frontier.WorkBand.Banks
