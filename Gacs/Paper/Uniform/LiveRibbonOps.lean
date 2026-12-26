module

public import Gacs.Paper.Uniform.LiveRibbonQuiet
public import Gacs.Paper.Uniform.LiveLocalTracks

/-! §§19.7–11. Exact local low-band actions for the systematic
packet pass. Describe only the ordinary rows between courier
calls, including each repeat of the pointwise vote. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.Repair
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z : ℕ}

def modify (b : ℕ) (op : Act) := fun k => if k = b then op else Act.keep

def copyAct (a : ℕ) := Act.copy (none,low a)
def voteAct (a : ℕ) := Act.vote (none,low a) (none,low (a+1)) (none,low (a+2))

def installs (q : Task) (f : ℕ → Act) : Prop :=
  q.leg = none ∧ ∀ o : Orders, o.put = none → o.get = none →
    let w := Live.merge (q.assign o) ((q.pending.map wires).getD {}).wide
    w.put = none ∧ w.get = none ∧
      ∀ k, Mail.code o k false = Mail.idle → Mail.code w k false = (none,f k)

theorem installs_idle : installs blank (fun _ => Act.keep) :=
  ⟨rfl,fun _ l g => ⟨l,g,fun _ e => e⟩⟩

theorem installs_copy (u : Visit) (on : Bool) (a b z t : ℕ) (sz : b < 30) :
    installs (u.payload on (.bank a z) (.bank b z) t) (modify b (copyAct a)) := by
  refine ⟨rfl,fun o l g => ?_⟩
  let e := Need.mk u.s u.addr (t%u.code) (.payload (decide (u.code ≤ t))) on (.bank a z) (.bank b z)
  have sc : e.scope.number ≤ 2 := by
    change 1+(decide (u.code ≤ t)).toNat ≤ 2
    cases decide (u.code ≤ t) <;> decide
  let m := Live.merge o (wires e).wide
  refine ⟨l,g,?_⟩
  intro k old
  change Mail.code m k false = _
  unfold m
  rw [cleanCopy e sc sz]
  have x : o.move (low k) = none := (Prod.mk.inj old).1
  have y : o.action (low k) = .keep := (Prod.mk.inj old).2
  change o.move (Slot.box k false) = _ at x
  change o.action (Slot.box k false) = _ at y
  simp only [e,Track.slot,Mail.code,Live.merge,Orders.pair,Orders.take,Orders.act,
    Mail.equality,Bool.false_eq_true,and_false,and_true,ite_false,modify,copyAct,low]
  by_cases eq : k = b <;> simp [eq] at x y ⊢
  simp [x,y]

theorem installs_vote (b a : ℕ) :
    installs (tally b a) (modify b (voteAct a)) := by
  refine ⟨rfl,fun o l g => ⟨l,g,?_⟩⟩
  intro k old
  change Mail.code (Orders.majority o b a (a+1) (a+2)) k false = _
  by_cases eq : k = b
  · have x := (Prod.mk.inj old).1
    simp [Mail.code,Orders.majority,Orders.act,Mail.equality,modify,voteAct,eq,low] at x ⊢
    exact x
  simp only [Mail.code,Orders.majority,Orders.act,Mail.equality,eq,false_and,ite_false,modify]
  exact old


end
end Gacs.Paper.Uniform.Live.Systematic.Repair
