module

public import Gacs.Paper.Frontier.DuetPairPrintGoal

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

/-- What must remain clean at a sampled bit. No obligation on the
other sites of this colony between the two successful passes. -/
structure Line {p : Design} (j : Stage p δ) (o : ℤ) (u v₀ : Time) (b : Bool)
    (l : Fin 3) (i : ℕ) : Prop where
  inside : u < v₀
  live : ∀ t ∈ Set.Icc u v₀, let y := pitch j o i
    Mature (atCell j.A ⟨y,t⟩) (lossJ j.s) ∧
      Twelve.colony y (atCell j.A ⟨y,t⟩).toHead = o ∧
      (atCell j.A ⟨y,t⟩).color = b
  clear : ∀ t ∈ Set.Icc u v₀, viewed j.A (pitch j o i) t
  low : posAge j (pitch j o i) u < WorkBand.Cycle.Shelter.Duet.launch j.s l
  high : Rain.base j.s + 8000*j.s.Q ≤ posAge j (pitch j o i) v₀

def ReadGoal (l : Fin 3) : Prop :=
  ∀ {p : Design} {δ : ℝ} (r : Stage p δ) {o : ℤ} {d : Bool} {a b : Time} {i : ℕ},
    Line r o a b d l i → i < r.s.Q → ∀ t ∈ Set.Ioc a b,
    let x := pitch r o i
    switch r.h x t →
    ∃ v, PhysicalRead r.A x v t ∧ posAge r x v ≤ posAge r x t ∧
      posAge r x t ≤ posAge r x v + 1 ∧ (launch r.s l ≤ posAge r x v → a < v)

def MomentGoal (l : Fin 3) : Prop :=
  ∀ {p : Design} {δ : ℝ} (r : Stage p δ) {o : ℤ} {d : Bool} {a b : Time} {i k : ℕ},
    Line r o a b d l i → i < r.s.Q →
    launch r.s l ≤ k → k < Rain.base r.s + 8000*r.s.Q →
    ∃ v t, a < v ∧ t ≤ b ∧ Write r (pitch r o i) v t k ∧
      ∀ u ∈ Set.Ico a t, posAge r (pitch r o i) u ≤ k

theorem read : ReadGoal l := by
  intro p δ r o d a b i studio site t atT x stamp
  have lived (v) (l : v ∈ Set.Icc a t) :=
    (studio.live v ⟨l.1,l.2.trans atT.2⟩ ).1
  obtain ⟨u,act⟩ := capture r x (fun v e => (lived v e).live)
    (studio.clear t ⟨atT.1.le,atT.2⟩) atT.1 stamp
  have last := lived t ⟨atT.1.le,le_rfl⟩
  have m : Mature (atCell r.A ⟨x,u⟩) (lossJ r.s) := by
    have k := max_lt atT.1 act.before
    have prior : Mature (atCell r.A ⟨x,max a u⟩) (lossJ r.s) :=
      lived _ ⟨le_max_left _ _,k.le⟩
    have same : atCell r.A ⟨x,max a u⟩ = atCell r.A ⟨x,u⟩ :=
      congrArg (fun z => (r.cell z).2.core.val) (act.held _ (le_max_right _ _) k)
    exact same ▸ prior
  have call := r.physical _ _ _ act.called
  have paid := debit call m.live last.live m.former last.former
  have first : posAge r x u ≤ posAge r x t := paid.1
  have fee : 132*posAge r x t + (r.data x u).marchWait.val ≤
       132*posAge r x u + (r.data x t).marchWait.val + 1 := paid.2
  have bound : (r.data x t).marchWait.val ≤ 132 := Nat.le_of_lt_succ (r.data x t).marchWait.isLt
  refine ⟨u,act,first,by omega,?_⟩
  intro early
  by_contra! before
  have eq : posAge r x a = posAge r x u := congrArg
    (fun z => (r.cell z).2.core.val.age.val) (act.held _ before atT.1)
  exact (studio.low).not_ge (early.trans eq.ge)

theorem moment : MomentGoal l := by
  intro p δ r o d a b i k studio site start stop
  let x := pitch r o i
  have low := (studio.low).le.trans start
  have high := stop.trans_le (studio.high)
  obtain ⟨t,ht,h,stamp,pass,previous⟩ := Seventeen.firstExit
    (P:=fun z => (r.cell z).2.core.val.age.val ≤ k) (x:=x)
    r.ground.regular.right r.ground.regular.finite studio.inside.le low high.not_ge
  obtain ⟨u,act,_,step,warm⟩ := read (l:=l) r studio site t ⟨ht,h⟩ stamp
  change ¬posAge r (pitch r o i) t ≤ k at pass
  have spent : k ≤ posAge r (pitch r o i) u := by omega
  have date := warm (start.trans spent)
  have before : posAge r (pitch r o i) u ≤ k := previous _ date.le act.before
  exact ⟨u,t,date,h,⟨stamp,act,le_antisymm before spent,by omega⟩,fun _ wt => previous _ wt.1 wt.2⟩

def EnterGoal (l : Fin 3) : Prop :=
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {b : Bool} {u v₀ : Time},
    ∀ i, Line j o u v₀ b l i → i < j.s.Q → ∀ k, Rain.turn j.s l < k →
    k ≤ Rain.base j.s + 1600*j.s.Q →
    ∃ t, Enter (a:=a) j o u v₀ i k t

def CutGoal (l : Fin 3) : Prop :=
  ∀ {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {b : Bool} {u v₀ : Time},
    ∀ i, Line j o u v₀ b l i → i < j.s.Q → ∀ k, Rain.turn j.s l < k →
    k ≤ Rain.base j.s + 1600*j.s.Q →
    let t := face (a:=a) j o u v₀ i k
    Enter (a:=a) j o u v₀ i k t ∧
      ∃ q, u < q ∧ PhysicalRead j.A (pitch j o i) q t ∧
        tickAt j (pitch j o i) q + 1 = k

theorem reach (row : Line j o u v₀ b l i) (site : i < j.s.Q)
    (low : Rain.turn j.s l < k) (high : k ≤ Rain.base j.s + 1600*j.s.Q) :
    ∃ t, Enter (a:=a) j o u v₀ i k t ∧
      ∃ q, u < q ∧ PhysicalRead j.A (pitch j o i) q t ∧ tickAt j (pitch j o i) q + 1 = k := by
  have bottom := (extent j.s l).1
  let age := Rain.base j.s + 5*(k-Rain.base j.s)-1
  obtain ⟨v,t,startAt,endAt,call,first⟩ :=
    moment (l:=l) j row site (k:=age)
      (by unfold age WorkBand.Cycle.Shelter.Duet.launch;unfold Rain.turn Rain.width at low;omega)
      (by unfold age;omega)
  refine ⟨t,⟨startAt.trans call.paid.before,endAt,?_,?_⟩,v,startAt,call.paid,?_⟩
  · unfold tickAt
    rw [call.next]
    unfold Rain.clock age
    omega
  · intro q date
    have src := first q date
    unfold age at src
    unfold tickAt Rain.clock
    omega
  unfold tickAt
  rw [call.age]
  unfold Rain.clock age
  omega

theorem enter : EnterGoal l := by
  intro g K a δ j o b u v₀ i row site k low high
  obtain ⟨t,h,_⟩ := reach (a:=a) row site low high
  exact ⟨t,h⟩

theorem cut : CutGoal l := by
  intro g K a δ j o b u v₀ i row site k start stop
  have h := enter (l:=l) a j i row site k start stop
  have first : Enter (a:=a) j o u v₀ i k (face (a:=a) j o u v₀ i k) := by
    unfold face
    rw [dite_eq_left h];exact h.choose_spec
  refine ⟨first,?_⟩
  obtain ⟨t,e,act⟩ := reach (a:=a) row site start stop
  have eq : face (a:=a) j o u v₀ i k = t := by
    rcases lt_trichotomy (face (a:=a) j o u v₀ i k) t with lt|eq|gt
    · exact False.elim ((e.2.2.2 _ ⟨first.1.le,lt⟩).ne first.2.2.1)
    · exact eq
    exact False.elim ((first.2.2.2 _ ⟨e.1.le,gt⟩).ne e.2.2.1)
  exact eq.symm ▸ act


end Strand
end
end Gacs.Paper.Frontier.Cradle.Glass

