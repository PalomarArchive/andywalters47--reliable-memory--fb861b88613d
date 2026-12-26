module

public import Gacs.Paper.Frontier.CallerEffectiveRead
public import Gacs.Paper.Frontier.CallerFullPort

/-! §§10,19.7. At every ordinary call the canonical reader sees the local member, its age, address and old register file. The right terminal at a prefix pitch is that of the physical next member at the same old read time. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Caller
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Live.Parity
open Live.Caller (outcome)
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
open Stage.Ballot (ageAt sourceAt)
open Fifteen
variable {x : ℤ} {u b t w z : Time}
open Stage
open Live.Caller.Last (slot firing valid provides)
variable {o : ℤ} {i : ℕ} {l : Fin 3} {bit : Bool}
namespace Field
variable {start finish : ℕ} {q v d r : Time}
variable (ray : Survey a j o u b m)
open Live.Caller.PulseIO (opening ops)
open Live.Parity.Pulse
variable {f : ℕ → Orders} {k : ℕ}
open Live.Caller.PulseIO (phase)
open Live.Caller.Last (row hasSlot)
variable {z₀ : ℕ}
variable (awake : ¬wipe a j o u b)
variable (on : i < j.s.Q)

open Live.Caller.Panel
open Live.Systematic
open Live.Caller.Ballots
variable {ell : Option (Fin 3)} {w₀ : ℕ}
variable (low : lowRow j.r j.h o u) (room : 400000000 ≤ j.s.plan.R)

def sampleAt (o : ℤ) (i : ℕ) (q : Time) :=
  portsAt a.frame j.n (readAt a j (Nineteen.place j.s o i) q)

structure ViewOf (o : ℤ) (i : ℕ) (q v : Time) (z : Ten.Input View) : Prop where
  member : z.center.head.member = true
  addr : z.center.head.addr = ↑i
  day : z.center.head.age = clockAt a j o i q
  old : z.center.old = bank a.frame j.n (atPitch a j o q i)
  effect : ∃ (aux : ℕ) (adv : Bool), ∀ k < Live.Ribbon.count, pin a j k (atPitch a j o v i) =
      (issueWith Live.Recover.Receiver.program j.s ⟨.guarded,305,aux⟩ z false adv).mail.narrow k

def contribution (o : ℤ) (i : ℕ) (ell : Option (Fin 3)) (q : Time) :=
  if ell.isSome then terminal a.frame j.n (atPitch a j o q (i+1)) else false

include on
theorem inStrip (zone : j.RimStrip o u b m) (time : u+j.s.high ≤ b) (lo : u < q) (hi : v ≤ b)
    (call : PhysicalRead j.A (Nineteen.place j.s o i) q v) :
    ViewOf a j o i q v (sampleAt a j o i q) := by
  let x := Nineteen.place j.s o i
  have tm : q ∈ Set.Icc u b := ⟨lo.le,call.before.le.trans hi⟩
  have live : (j.cell (atPitch a j o q i)).2.kind = .member :=
    ((zone.rows _ tm).2.2 _ on).2
  have kept : (j.cell (atPitch a j o v i)).2.kind = .member :=
    ((zone.rows v ⟨lo.le.trans call.before.le,hi⟩).2.2 _ on).2
  have addr := pitch a j (zone.rows _ tm) on
  obtain ⟨aux,adv,⟨head,old⟩,back⟩ := fullStep (n:=j.n) a call.called
    (show (j.cell (atPitch a j o v i)).2.kind.live by rw [kept];decide)
    (Ballot.notCut zone on time _ tm).ne
  let z := sampleAt a j o i q
  have h : z.center.head = face (j.cell (atPitch a j o q i)).2 z.center.old.fresh := by
    exact head.trans (by rw [show z.center.old = bank a.frame j.n (atPitch a j o q i) from old]; rfl)
  refine ⟨?_,?_,?_,old,aux,adv,back⟩
  · rw [show (sampleAt a j o i q).center.head = _ from h];exact decide_eq_true live
  · rw [show (sampleAt a j o i q).center.head = _ from h];exact addr
  · rw [show (sampleAt a j o i q).center.head = _ from h];rfl

include ray on
theorem aperture (lo : u < q) (hi : v ≤ b)
    (call : PhysicalRead j.A (Nineteen.place j.s o i) q v) :
    ViewOf a j o i q v (sampleAt a j o i q) := by
  exact inStrip a j on ray.strip ray.time lo hi call

theorem receives (pos : i+1 < j.s.Q) (date : q ∈ Set.Icc u b) (ell : Option (Fin 3)) :
    supplied (sampleAt a j o i q) ell = contribution a j o i ell q := by
  have next : (readAt a j (Nineteen.place j.s o i) q).side true = atPitch a j o q (i+1) :=
    contact a j ray on date (some true,0) ⟨Or.inl (by decide),by simp,pos⟩ rfl
  let x := readAt a j (Nineteen.place j.s o i) q
  have left : (a.frame.cell j.n (x.side true)).2.kind = .member := by
    change (j.cell ((readAt a j (Nineteen.place j.s o i) q).side true)).2.kind = _
    rw [next];exact ((ray.strip.rows _ date).2.2 _ pos).2
  obtain ⟨live,bit⟩ := port a.frame x left
  cases ell with
  | none => rfl
  | some l =>
    change (((portsAt a.frame j.n x).side true).head.live && ((portsAt a.frame j.n x).side true).bit) = _
    rw [live,Bool.true_and,bit,show x.side true = _ from next];rfl

end Field

end
end Gacs.Paper.Frontier.Caller
