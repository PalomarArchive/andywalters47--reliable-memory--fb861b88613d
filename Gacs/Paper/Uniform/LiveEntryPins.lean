module

public import Gacs.Paper.Uniform.LiveRibbonResult

/-! §19.5. Observe each physical wide information bit through
its own projected thread. The virtual adjacent pins and odd
labels are zero. This projection enters no transition. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.Recover
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Repair
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z : ℕ}

open Strong (Word)

def real (k : ℕ) := k < 44 ∧ k%2 = 0
def watches (b : ℕ) := b < 22 ∧ watch (2*b)

def pinsAt {w : ℕ} (u : ℕ → Word w) (j : Fin w) : Thread :=
  fun k => if real k then u (k/2) j else false

theorem lowPin {w : ℕ} (u : ℕ → Word w) (j : Fin w) (e : a < 22) :
    pinsAt u j (2*a) = u a j := by
  have q : real (2*a) := by unfold real;omega
  rw [pinsAt,ite_eq_left q,Nat.mul_div_cancel_left _ (by decide)]

theorem size (e : watches k) : k < 22 := e.1
theorem elsewhere (e : watches k) : k ≠ Slot.hold := by unfold watches watch at e;unfold Slot.hold;omega

def readsAs (q : Task) (k : ℕ) (u : Act) :=
  q.leg = none ∧ ∀ o : Orders, o.put = none → o.get = none → Mail.code o k false = Mail.idle →
    let w := Live.merge (q.assign o) ((q.pending.map wires).getD {}).wide
    w.put = none ∧ Mail.code w k false = (none,u)

theorem fromInstall {q : Task} {f : ℕ → Act} (op : installs q f) (k : ℕ) :
    readsAs q k (f k) :=
  ⟨op.1,fun o a b u => ⟨(op.2 o a b).1,(op.2 o a b).2.2 k u⟩⟩

theorem direct (w : Visit) (u : Bool) (a b t : ℕ) (hb : b < 30) :
    installs (w.comp u a b t) (modify b (copyAct a)) := by
  refine ⟨rfl,fun o l g => ?_⟩
  let e := Need.mk w.s w.addr t .complement u (whole a) (whole b)
  let m := Live.merge o (wires e).wide
  refine ⟨l,g,?_⟩
  intro k old
  change Mail.code m k false = _
  unfold m
  rw [cleanCopy e (by change 0 ≤ 2;decide) hb]
  have x : o.move (Slot.box k false) = none := (Prod.mk.inj old).1
  have y : o.action (Slot.box k false) = .keep := (Prod.mk.inj old).2
  simp only [e,whole,Track.slot,Mail.code,Live.merge,Orders.pair,Orders.take,Orders.act,
    Mail.equality,Bool.false_eq_true,and_false,and_true,ite_false,Repair.modify,copyAct,low]
  by_cases eq : k = b <;> simp [eq] at x y ⊢
  simp [x,y]

variable {w : ℕ} (u z : ℕ → Word w)

structure Moves (q : Task) (u z : ℕ → Word w) : Prop where
  keep : ∀ k, watches k → readsAs q k .keep → z k = u k
  copy : ∀ k a, watches k → a < 22 → readsAs q k (copyAct a) → z k = u a
  tally : ∀ k, watches k → readsAs q k (voteAct 19) →
    ∀ j, z k j = Live.majority (u 19 j) (u 20 j) (u 21 j)

def Models (q : Task) (f : Systematic.Action) :=
  ∀ (w : ℕ) (u z : ℕ → Word w), Moves q u z →
    ∀ j, runs f (pinsAt u j) (pinsAt z j)

theorem skipped (q : Task) (e : ∀ k, watches k → readsAs q k .keep) : Models q id := by
  intro w u z move j k hk
  change pinsAt _ _ _ = pinsAt _ _ _
  by_cases h : real k
  · have eq : 2*(k/2) = k := by unfold real at h;omega
    have r : watches (k/2) := ⟨by unfold real at h;omega, by rw [eq];exact hk.1⟩
    rw [pinsAt,ite_eq_left h,pinsAt,ite_eq_left h,move.keep _ r (e _ r)]
  rw [pinsAt,ite_eq_right h,pinsAt,ite_eq_right h]

theorem idleOp : Models blank id :=
  skipped _ (fun k _ => fromInstall installs_idle k)

end
end Gacs.Paper.Uniform.Live.Systematic.Recover
