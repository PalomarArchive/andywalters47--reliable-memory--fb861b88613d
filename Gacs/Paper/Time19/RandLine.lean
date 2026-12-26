module

public import Gacs.Paper.Uniform.LiveSame23
public import Gacs.Paper.Time19.RandDispatch

/-! Input to the real scope-six operation on one physical read. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Fifteen Gacs.Paper.Uniform
open Frontier.Caller Frontier.Caller.Field Stage WorkBand
open Live Live.Systematic Live.Parity Live.Caller.Last Live.Caller.Ballots
open scoped Classical Template.Eval Control
noncomputable section

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {lo hi t v : Time} {pivot i k : ℕ}

def wireIn (o : ℤ) (i : ℕ) (t : Time) :=
  if i = 0 then (bank a.frame j.n (atPitch a j o t i)).retained
  else pin a j relay (atPitch a j o t (i-1))

theorem leftWire (P : Tower) {n : ℕ} (arg : Ten.Input (P.floor n).S)
    (mem : (P.cell n (arg.side false)).2.kind = .member) :
    seen ((Frontier.Caller.Field.portsAt P n arg).side false) (bank P n (arg.side false)) := by
  cases n with
  | zero => exact bottomSide P arg false mem
  | succ n => exact upperSide P arg false mem

variable (b : Stretch j o lo hi pivot) (on : i < j.s.Q) (dt : t ∈ Set.Icc lo hi)
  (dv : v ∈ Set.Icc lo hi) (call : Gap15.producedAt j.A (WorkBand.point j o i) t v)
include b on dt dv call

theorem cutView : ViewOf a j o i t v (sampleAt a j o i t) := by
  have live := (b.identified on dt).1
  have keep := (b.identified on dv).1
  have pos := (b.identified on dt).2
  obtain ⟨aux,adv,⟨head,old⟩,back⟩ := fullStep (n:=j.n) a call
    (show (j.cell (atPitch a j o v i)).2.kind.live by rw [show (j.cell (atPitch a j o v i)).2.kind = .member from keep];decide)
    (Ballot.notCut b.strip on b.time _ dt).ne
  let z := sampleAt a j o i t
  have h : z.center.head = face (j.cell (atPitch a j o t i)).2 z.center.old.fresh := by
    exact head.trans (by rw [show z.center.old = bank a.frame j.n (atPitch a j o t i) from old];rfl)
  refine ⟨?_,?_,?_,old,aux,adv,back⟩
  · rw [show (sampleAt a j o i t).center.head = _ from h];exact decide_eq_true live
  · rw [show (sampleAt a j o i t).center.head = _ from h];exact pos
  · rw [show (sampleAt a j o i t).center.head = _ from h];rfl

theorem writeWire (low : firstAge j.s ≤ heightAt j o i t) (high : heightAt j o i t < endAge j.s)
    (dest : k = Systematic.relay ∨ k = Header.prepared ∧ i = Desk.stem Access.fixed j.s) :
    pin a j k (atPitch a j o v i) = wireIn a j o i t := by
  have view := cutView a j b on dt dv call
  obtain ⟨aux,adv,eq⟩ := view.effect
  let q := sampleAt a j o i t
  have d : driver (Live.Caller.selected j.s ⟨.guarded,305,aux⟩ q) k (Systematic.forward i) := by
    have h := (Live.Caller.Ballots.times none (charge a j)).2.2.2
    change endAge j.s + 1 + 1 < j.s.process at h
    rw [computes q aux view.member view.addr view.day
      (show heightAt j o i t < j.s.process by omega)]
    exact feedPin (charge a j) low high dest
  have hit : k = Systematic.relay ∨ k = Header.prepared := dest.imp_right And.left
  have young : (sampleAt a j o i t).center.head.age < j.s.process := by
    have h := (Live.Caller.Ballots.times none (charge a j)).2.2.2
    change endAge j.s + 1 + 1 < j.s.process at h
    exact lt_of_eq_of_lt view.day (show heightAt j o i t < j.s.process by omega)
  refine (eq k (by rcases hit with rfl|rfl <;> decide)).trans ?_
  rw [Gacs.Paper.Uniform.Live.Deck23.issue_other _ _ _ _ _ _ _ _ (by rcases hit with rfl|rfl <;> decide)]
  dsimp only [rawIssue]
  simp only [Live.Protection.before young]
  refine (feedWord q _ _ d view.addr hit).trans ?_
  unfold feedAt wireIn
  split
  · rw [show q.center.old = _ from view.old]
  rename_i pos
  have ray := surveyed a j b.strip b.time b.late b.start b.room
  have left : i-1 < j.s.Q := by omega
  have next : (readAt a j (Nineteen.place j.s o i) t).side false = atPitch a j o t (i-1) :=
    contact a j ray on dt (some false,0) ⟨Or.inl (by decide),fun _ => by omega,left⟩ rfl
  let x := readAt a j (Nineteen.place j.s o i) t
  have mem : (a.frame.cell j.n (x.side false)).2.kind = .member := by
    rw [show x.side false = _ from next]
    exact (b.identified left dt).1
  have s := leftWire a.frame x mem
  rw [show (q.side false).head.live = true from s.1,Bool.true_and,
    show (q.side false).old.narrow = _ from s.2, show x.side false = _ from next]
  rfl

end
end Gacs.Paper.Frontier.Time19
