module

public import Gacs.Paper.Uniform.LiveParityCompared

/-! §19.5. The actual parity literal, with the member clock derived from the clean trajectory, supplies all information projections until Process. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section


open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open scoped Classical Template.Eval
namespace Warp
open Systematic
variable {v : Visit} {i j t n b k : ℕ}

open Pulse Pulse.BusRun Systematic.Repair
variable {p : Plan} {m : ℕ} {V : Literal p m} {s : Level} {D : Seed s}
    {x : ℤ} {z r : ℕ} {y : Wave.Triple s}

variable (ok : Height.Scale s.plan r) (codec : p.codec = Syntax.program)
    (fund : Funded V (task y)) (root : Turn.seat s.next x = 0)
    (boundAt : i < s.next.Q)
include ok codec fund root boundAt

set_option maxHeartbeats 1100000 in
theorem ordinaryProjection :
    ordinaryDays (visitAt p s i) (wire V D x i) := by
  intro t start finish call
  apply projected
  intro k hk
  have a : Wave.inside s.next i := ⟨by omega,by omega⟩
  let w := D.trace V y root
  let u := D.site V x t i
  have age : Eval.age u = Wave.count s.next i t := w.age finish a (Wave.warm start)
  have pre : Eval.age u < u.s.process := by
    rw [age]; change Wave.count s.next i t < s.next.process
    unfold Wave.count; change t < 132*s.next.process at finish;omega
  have go : u.s.compute ≤ Eval.age u := by rw [age];exact start
  have reach : k < Ribbon.count := by
    have g := hk.1;unfold Systematic.watch at g;unfold Ribbon.count;omega
  have cl := D.initial V (show t ≤ 132*s.next.process from finish.le) (Wave.warm start)
  have l := (Seed.returned cl x i fund).narrow k reach
  have st : Systematic.line V D x i (t+1) k =
      (current (D.site V x (t+1) i)).old.narrow k := by
    rw [Systematic.line,lines,feed,ite_eq_left hk.1.stored]
  have cut : Access.cut u.blur = false := by
    rw [Access.cut,decide_eq_false_iff_not]
    intro e
    have late : Eval.age u = u.s.U-1 := e.1.1
    have h := stages u.s
    omega
  rw [st,l,Access.reply,cut]
  have here : (current u.blur).head.member = true := decide_eq_true (Seed.member cl _ _)
  have whereAt : (current u.blur).head.addr = i := w.address t finish i a
  have zz : visitAt p s i = Systematic.visit u.s (p.cfg u.s) (current u.blur) := by
    rw [Systematic.visit,whereAt];rfl
  have job : ordinary ((visitAt p s i).compute (clock s.next (Eval.age u))) := by
    rw [age];exact call
  refine (direct codec (looks (Access.input u.blur)) (adv u.blur) job
    (by change Wave.inside s.next (current u.blur).head.addr;rw [whereAt];exact a)
    ok (p.cfg u.s) zz here go pre hk).trans ?_
  change (looks (Access.input u.blur)).center.head.age = _ at age
  rw [age];rfl

/-- Exactly the adjacency pins that the local evaluator consumes. -/
def Linked (V : Literal p m) (D : Seed s) (x : ℤ) :=
  ∀ i : ℤ, Wave.inside s.next i → ∀ t, date s.next i s.next.compute ≤ t →
    t ≤ 132*s.next.process → ∀ j, Systematic.line V D x i t (Ribbon.adj j) = true

variable (md : p.mode = .guarded) (setup : p.setup = 305) (cap : Slot.boxes ≤ mailCount s)
    (mail : Linked V D x)
include md setup cap mail

theorem composed :
    Systematic.Flow (visitAt p s i) (view (visitAt p s i) (wire V D x i)) := by
  have a : Wave.inside s.next i := ⟨by omega,by omega⟩
  refine flow fund.ready a (ordinaryProjection ok codec fund root boundAt)
    (rechecked md setup codec fund cap ok root boundAt) ?_
  intro t lo hi j
  have h : see (used s i) (Ribbon.adj j) := Or.inl (by unfold Ribbon.adj;omega)
  simp only [Systematic.shifted,wire,clip,ite_eq_left h]
  exact (mail _ a _ le_rfl (Systematic.limit a) j).trans
    (mail _ a _ lo hi.le j).symm


end Warp

end
end Gacs.Paper.Uniform.Live.Parity

