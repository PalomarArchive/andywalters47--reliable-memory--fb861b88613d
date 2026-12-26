module

public import Gacs.Paper.Frontier.DuetStrandKeep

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

open WorkBand.Cycle.Shelter.Duet
namespace Strand
open SelfOrg Control FirstHue Seventeen
variable {panel : Fin 3}
def HeaderGoal (panel : Fin 3) : Prop :=
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {b : Bool} {i : ℕ} {u v q t : Time},
    Line j o u v b panel i → i < j.s.Q → u ≤ q → t ≤ v →
    PhysicalRead j.A (pitch j o i) q t →
    tickAt j (pitch j o i) q < Rain.base j.s + 1600*j.s.Q →
    let x := eye a j o i q
    x.center.head.member = false ∧ x.center.head.live = true ∧
    HomeBand.position j.s x.center.head.addr = i ∧ Rain.clock j.s x.center.head.age = tickAt j (pitch j o i) q ∧
    x.center.old.narrow = tapeAt (a:=a) j o i q ∧ x.center.color = Stage.Launch.tone (atCell j.A ⟨pitch j o i,q⟩) ∧
    ∃ (aux : ℕ) (adv : Bool), tapeAt (a:=a) j o i t =
      (issueWith Emergence.program j.s ⟨.guarded,305,aux⟩ x false adv).mail.narrow

theorem header : HeaderGoal panel := by
  intro g K a δ j o b i u v q t row site lo hi act age y
  let x := pitch j o i
  obtain ⟨m,base,_⟩ := row.live q ⟨lo,act.before.le.trans hi⟩
  have live := (row.live t ⟨lo.trans act.before.le,hi⟩).1.live
  have funds : 400000000 ≤ j.s.plan.R := Stage.Pending.room_of_width j.s a.margins.smallGap
  have cost := (Rain.cost.1 j.s funds).2.1
  obtain ⟨_,_,_,_,mid,last⟩ := stages j.s
  have high₀ : posAge j (pitch j o i) q < Rain.base j.s + 8000*j.s.Q := by
    unfold tickAt Rain.clock at age
    omega
  have high := high₀.trans_le cost
  have lift := clipped a j act m.live live (high.trans (mid.trans last)).ne
  obtain ⟨head,color,before,applied⟩ := lift
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have idx : Twelve.index (atCell j.A ⟨x,q⟩).toHead = i := by
    apply mul_right_cancel₀ pos.ne'
    change o + (i:ℤ)*j.s.B - Twelve.index (atCell j.A ⟨x,q⟩).toHead*j.s.B = o at base
    omega
  refine ⟨?_,?_,?_,?_,congrArg Memory.narrow before,color.trans (printTone_nonmember (d:=j.data x q) m.live m.former),applied⟩
  · rw [show y.center.head = _ from head]; exact decide_eq_false m.former
  · rw [show y.center.head = _ from head]; exact decide_eq_true m.live
  · rw [show y.center.head = _ from head]
    exact Int.ofNat_inj.mp ((HomeBand.addresses.1 j.s (j.data x q).core.val.addr).trans idx)
  · rw [show y.center.head = _ from head];rfl

def FireGoal (panel : Fin 3) : Prop :=
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {b : Bool} {u v₀ : Time},
    ∀ i, Line j o u v₀ b panel i → i < j.s.Q → ∀ q t, u ≤ q → t ≤ v₀ →
    PhysicalRead j.A (pitch j o i) q t → ∀ (l : Fin 3) k, k < 512*j.s.Q →
    tickAt j (pitch j o i) q = Rain.turn j.s l + k →
    let x := eye a j o i q
    Ballot.slot j.s l i k x ∧ x.center.old.narrow = tapeAt (a:=a) j o i q ∧
      x.center.color = Stage.Launch.tone (atCell j.A ⟨pitch j o i,q⟩) ∧ tapeAt (a:=a) j o i t = Ballot.paint j.s l k x

theorem fire : FireGoal panel := by
  intro g K a δ j o b u v₀ i row site q t hq ht call l k lim age
  have cap := Nat.mul_le_mul_right (Rain.width j.s) (show l.val+1 ≤ 3 from l.isLt)
  rw [Nat.succ_mul] at cap
  have late : tickAt j (pitch j o i) q < Rain.base j.s + 1600*j.s.Q := by
    unfold Rain.turn Rain.width at age
    unfold Rain.width at cap
    omega
  obtain ⟨mem,live,loc,old,tape,col,aux,adv,act⟩ :=
    header a j row site hq ht call late
  have job : Ballot.slot j.s l i k (eye a j o i q) :=
    ⟨mem,live,loc,old.trans age⟩
  exact ⟨job,tape,col,act.trans (Ballot.applyPass j.s
    (Stage.Pending.room_of_width j.s a.margins.smallGap) i l k _ job lim aux false adv)⟩


def TallyGoal (panel : Fin 3) : Prop :=
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {b : Bool} {u v₀ : Time},
    ∀ i, Line j o u v₀ b panel i → i < j.s.Q → ∀ q t, u ≤ q → t ≤ v₀ →
    PhysicalRead j.A (pitch j o i) q t → 
    Rain.verdict j.s ≤ tickAt j (pitch j o i) q →
    tickAt j (pitch j o i) q < Rain.base j.s + 1600*j.s.Q →
    let x := eye a j o i q
    HomeBand.position j.s x.center.head.addr = i ∧
    x.center.old.narrow = tapeAt (a:=a) j o i q ∧ tapeAt (a:=a) j o i t = Rain.cast j.s x

theorem tally : TallyGoal panel := by
  intro g K a δ j o b u v₀ i row site q t hq ht call early late
  obtain ⟨mem,live,loc,old,tape,_,aux,adv,act⟩ :=
    header a j row site hq ht call late
  exact ⟨loc,tape,act.trans (Ballot.applyVote j.s
    (Stage.Pending.room_of_width j.s a.margins.smallGap) _ mem live
      (old.symm ▸ early) (old.symm ▸ late) aux false adv)⟩


end Strand
end
end Gacs.Paper.Frontier.Cradle.Glass

