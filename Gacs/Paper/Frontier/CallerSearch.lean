module

public import Gacs.Paper.Gap15.RimAge
public import Gacs.Paper.Frontier.CallerFlow

/-! §§16.4,19.11. Extract the last effective source for any locally preserved tuple on a subinterval of a full row. Actual dates may cut into the call grid, and time reversal in the recorded age is allowed. -/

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

def height (y : j.L.S) := (j.cell y).2.core.val.age.val

def directed (i phase : ℕ) {α : Type} (read old : j.L.S → α) :=
  ∀ {y y' : j.L.S}, Ten.allowed j.M.L j.M.Tr y y' →
    (j.cell y).2.kind = .member → (j.cell y').2.kind = .member →
    (j.cell y).2.core.val.addr.val = i → phase ≤ height a j y →
      read y' = if height a j y = phase then old y else read y

structure Edge (x : ℤ) (d r q v : Time) (n : ℕ) : Prop where
  below : d < q
  bound : v ≤ r
  call : PhysicalRead j.A x q v
  old : ageAt j x q = n
  new : ageAt j x v = n+1

variable (strip : j.RimStrip o u b m) (time : u+j.s.high ≤ b)
include strip time

theorem pick {d r : Time} (lo : u ≤ d) (hi : r ≤ b) (dates : d ≤ r) (on : i < j.s.Q)
    {α : Type} {read old : j.L.S → α} {phase : ℕ} (op : directed a j i phase read old)
    (low : ageAt j (Nineteen.place j.s o i) d < phase)
    (high : phase < ageAt j (Nineteen.place j.s o i) r) :
    let x := Nineteen.place j.s o i
    ∃ q v, Edge a j x d r q v phase ∧ old (j.h x q) = read (j.h x r) ∧
      read (j.h x v) = read (j.h x r) := by
  intro x
  have st := Ballot.column strip on time
  have run : MemberRun j.A x d r := ⟨j.ground,dates,
    fun t h => st.live t ⟨lo.trans h.1,h.2.trans hi⟩,fun t h => st.tests t ⟨lo.trans h.1,h.2.trans hi⟩⟩
  have safe : ∀ t ∈ Set.Icc d r, ageAt j x t < j.s.U-1 :=
    fun t h => Ballot.notCut strip on time t ⟨lo.trans h.1,h.2.trans hi⟩
  obtain ⟨q,v,start,stop,call,first,last,origin,wrote⟩ :=
    sourceAt run safe phase 0 read (fun t => old (j.h x t)) (by
      intro g k yes change
      obtain ⟨t,z,eq⟩ := PairGrid.active (A:=j.A) g run yes change
      refine ⟨t,z,eq,fun reached => ?_⟩
      have f : g.date k ∈ Set.Icc d r := ⟨(g.point yes.le).1,(g.point yes.le).2.1⟩
      have live : (j.cell (j.h x (g.date k))).2.kind = .member := run.live _ f
      have addr : (j.cell (j.h x (g.date k))).2.core.val.addr.val = i :=
        pitch a j (strip.rows _ ⟨lo.trans f.1,f.2.trans hi⟩) on
      have cur : j.h x t = j.h x (g.date k) := eq
      rw [← cur] at live addr
      exact op ⟨_,rfl,z.called⟩ live (run.live _ ⟨(g.point yes).1,(g.point yes).2.1⟩) addr reached)
      low high
  exact ⟨q,v,⟨start,stop,call,first,last⟩,origin,wrote⟩

end
end Gacs.Paper.Frontier.Caller

